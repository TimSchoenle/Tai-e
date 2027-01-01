/*
 * Tai-e: A Static Analysis Framework for Java
 *
 * Copyright (C) 2022 Tian Tan <tiantan@nju.edu.cn>
 * Copyright (C) 2022 Yue Li <yueli@nju.edu.cn>
 *
 * This file is part of Tai-e.
 *
 * Tai-e is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Lesser General Public License
 * as published by the Free Software Foundation, either version 3
 * of the License, or (at your option) any later version.
 *
 * Tai-e is distributed in the hope that it will be useful,but WITHOUT
 * ANY WARRANTY; without even the implied warranty of MERCHANTABILITY
 * or FITNESS FOR A PARTICULAR PURPOSE. See the GNU Lesser General
 * Public License for more details.
 *
 * You should have received a copy of the GNU Lesser General Public
 * License along with Tai-e. If not, see <https://www.gnu.org/licenses/>.
 */

package pascal.taie.language.natives;

import org.slf4j.Logger;
import org.slf4j.LoggerFactory;
import pascal.taie.ir.IR;
import pascal.taie.ir.IRBuildHelper;
import pascal.taie.ir.exp.ArrayAccess;
import pascal.taie.ir.exp.CastExp;
import pascal.taie.ir.exp.InstanceFieldAccess;
import pascal.taie.ir.exp.InvokeSpecial;
import pascal.taie.ir.exp.InvokeStatic;
import pascal.taie.ir.exp.InvokeVirtual;
import pascal.taie.ir.exp.NewArray;
import pascal.taie.ir.exp.NewInstance;
import pascal.taie.ir.exp.StaticFieldAccess;
import pascal.taie.ir.exp.Var;
import pascal.taie.ir.proginfo.ExceptionEntry;
import pascal.taie.ir.proginfo.MethodRef;
import pascal.taie.ir.stmt.Cast;
import pascal.taie.ir.stmt.Catch;
import pascal.taie.ir.stmt.Copy;
import pascal.taie.ir.stmt.Invoke;
import pascal.taie.ir.stmt.LoadArray;
import pascal.taie.ir.stmt.LoadField;
import pascal.taie.ir.stmt.New;
import pascal.taie.ir.stmt.Stmt;
import pascal.taie.ir.stmt.StoreArray;
import pascal.taie.ir.stmt.StoreField;
import pascal.taie.language.classes.ClassHierarchy;
import pascal.taie.language.classes.ClassNames;
import pascal.taie.language.classes.JClass;
import pascal.taie.language.classes.JField;
import pascal.taie.language.classes.JMethod;
import pascal.taie.language.classes.StringReps;
import pascal.taie.language.type.ArrayType;
import pascal.taie.language.type.BooleanType;
import pascal.taie.language.type.ByteType;
import pascal.taie.language.type.ClassType;
import pascal.taie.language.type.IntType;
import pascal.taie.language.type.PrimitiveType;
import pascal.taie.language.type.ReferenceType;
import pascal.taie.language.type.Type;
import pascal.taie.language.type.TypeSystem;

import java.io.IOException;
import java.io.ObjectInputStream;
import java.io.ObjectOutputStream;
import java.io.Serial;
import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.Map;
import java.util.function.Function;

import static pascal.taie.util.collection.Maps.newMap;

public class DefaultNativeModel implements NativeModel {

    private static final Logger logger = LoggerFactory.getLogger(DefaultNativeModel.class);

    private final TypeSystem typeSystem;

    private final ClassHierarchy hierarchy;

    private final int javaVersion;

    /**
     * Notes: add {@code transient} to manually control
     * the re-initialization of this field by {@link #initModels()}
     * during deserialization.
     *
     * @see #initModels()
     * @see #writeObject(ObjectOutputStream)
     * @see #readObject(ObjectInputStream)
     */
    private transient Map<JMethod, Function<JMethod, IR>> models = newMap();

    public DefaultNativeModel(TypeSystem typeSystem,
                              ClassHierarchy hierarchy,
                              int javaVersion) {
        this.typeSystem = typeSystem;
        this.hierarchy = hierarchy;
        this.javaVersion = javaVersion;
        initModels();
        checkModels();
    }

    @Override
    public IR buildNativeIR(JMethod method) {
        return models.getOrDefault(method, this::makeResult).apply(method);
    }

    /**
     * Creates the IR of a native without a model: a string, or an array of
     * strings or of primitive values, that it returns is made by it. A native
     * that returns another object returns none.
     */
    private IR makeResult(JMethod method) {
        Type type = method.getReturnType();
        if (type.equals(typeSystem.stringType())) {
            return allocate(method, typeSystem.stringType());
        }
        if (type instanceof ArrayType arrayType
                && (arrayType.baseType() instanceof PrimitiveType
                || arrayType.baseType().equals(typeSystem.stringType()))) {
            NativeBody body = new NativeBody(method);
            Var made = arrayType.baseType() instanceof PrimitiveType ? null : body.string();
            for (int dimension = 1; dimension <= arrayType.dimensions(); dimension++) {
                Var array = body.array(typeSystem.getArrayType(arrayType.baseType(), dimension));
                if (made != null) {
                    body.store(array, made);
                }
                made = array;
            }
            body.copy(body.helper.getReturnVar(), made);
            return body.build();
        }
        return new IRBuildHelper(method).buildEmpty();
    }

    /**
     * The version of the library from which on the models are checked: a
     * native, or a member of the library that a model uses, that the library
     * does not have is an error then, unless its whole class is absent from
     * the analyzed program.
     */
    private static final int CHECKED_VERSION = 25;

    /**
     * Builds each model, so that a member it uses and the library does not
     * have is found before the analysis and not when the native is reached. A
     * model that uses an absent class is dropped, and before
     * {@link #CHECKED_VERSION} one that uses any absent member.
     */
    private void checkModels() {
        for (JMethod method : List.copyOf(models.keySet())) {
            try {
                models.get(method).apply(method);
            } catch (AbsentException e) {
                logger.warn("No model of {}: {}", method, e.getMessage());
                models.remove(method);
            }
        }
    }

    /**
     * A class or member that a model uses is absent from the analyzed program.
     */
    private static class AbsentException extends RuntimeException {

        private AbsentException(String message) {
            super(message);
        }
    }

    private JMethod libraryMethod(String signature) {
        JMethod method = hierarchy.getJREMethod(signature);
        if (method == null) {
            throw missing(signature);
        }
        return method;
    }

    private JField libraryField(String signature) {
        JField field = hierarchy.getJREField(signature);
        if (field == null) {
            throw missing(signature);
        }
        return field;
    }

    private RuntimeException missing(String signature) {
        return javaVersion < CHECKED_VERSION
                || hierarchy.getJREClass(StringReps.getClassNameOf(signature)) == null
                ? new AbsentException(signature + " or its class is absent")
                : new IllegalArgumentException("a model uses " + signature
                        + ", which the library of Java " + javaVersion + " does not have");
    }

    private ClassType libraryType(String name) {
        if (hierarchy.getJREClass(name) == null) {
            throw new AbsentException("the class " + name + " is absent");
        }
        return typeSystem.getClassType(name);
    }

    private void initModels() {
        // --------------------------------------------------------------------
        // java.lang.Class
        // --------------------------------------------------------------------
        // Models Class.getDeclared*s0() methods.
        // Note that these modelling just return place holder objects,
        // which are not related to the receiver Class object.
        register("<java.lang.Class: java.lang.reflect.Constructor[] getDeclaredConstructors0(boolean)>", m ->
                allocateArray(m, typeSystem.getClassType(ClassNames.CONSTRUCTOR))
        );

        // --------------------------------------------------------------------
        // Strings and arrays of strings
        // --------------------------------------------------------------------
        // The virtual machine and the platform make what the following
        // natives return. The strings are no string literals: they have no
        // value that another analysis could read.
        for (String sig : List.of(
                // <java.lang.Class: java.lang.String initClassName()>
                // It also stores the name.
                "<java.lang.Class: java.lang.String initClassName()>",
                "<java.lang.Class: java.lang.String getSimpleBinaryName0()>",
                "<java.lang.Class: java.lang.String getGenericSignature0()>",
                "<java.lang.NullPointerException: java.lang.String getExtendedNPEMessage()>",
                "<java.lang.System: java.lang.String mapLibraryName(java.lang.String)>",
                // the environment of System.getenv()
                "<java.lang.ProcessEnvironment: java.lang.String environmentBlock()>",
                "<java.io.WinNTFileSystem: java.lang.String canonicalize0(java.lang.String)>",
                "<java.io.WinNTFileSystem: java.lang.String getFinalPath0(java.lang.String)>",
                "<java.io.WinNTFileSystem: java.lang.String getDriveDirectory(int)>",
                "<java.net.Inet4AddressImpl: java.lang.String getLocalHostName()>",
                "<java.net.Inet4AddressImpl: java.lang.String getHostByAddr(byte[])>",
                "<java.net.Inet6AddressImpl: java.lang.String getLocalHostName()>",
                "<java.net.Inet6AddressImpl: java.lang.String getHostByAddr(byte[])>",
                "<java.util.TimeZone: java.lang.String getSystemTimeZoneID(java.lang.String)>",
                "<java.util.TimeZone: java.lang.String getSystemGMTOffsetID()>",
                "<jdk.internal.loader.NativeLibraries: java.lang.String findBuiltinLib(java.lang.String)>",
                "<sun.nio.fs.WindowsNativeDispatcher: java.lang.String FindNextFile0(long,long)>",
                "<sun.nio.fs.WindowsNativeDispatcher: java.lang.String FormatMessage(int)>",
                "<sun.nio.fs.WindowsNativeDispatcher: java.lang.String GetFinalPathNameByHandle(long)>",
                "<sun.nio.fs.WindowsNativeDispatcher: java.lang.String GetFullPathName0(long)>",
                "<sun.nio.fs.WindowsNativeDispatcher: java.lang.String GetVolumePathName0(long)>")) {
            register(sig, m -> allocate(m, typeSystem.stringType()));
        }
        for (String sig : List.of(
                "<java.io.WinNTFileSystem: java.lang.String[] list0(java.io.File)>",
                // the names and values of the system properties
                "<jdk.internal.util.SystemProps$Raw: java.lang.String[] vmProperties()>",
                "<jdk.internal.util.SystemProps$Raw: java.lang.String[] platformProperties()>",
                "<sun.management.VMManagementImpl: java.lang.String[] getVmArguments0()>")) {
            register(sig, m -> allocateArray(m, typeSystem.stringType()));
        }

        // --------------------------------------------------------------------
        // Objects that a native fills in
        // --------------------------------------------------------------------
        // <sun.nio.fs.WindowsNativeDispatcher: void FindFirstFile0(long,FirstFile)>
        register("<sun.nio.fs.WindowsNativeDispatcher: void FindFirstFile0(long,sun.nio.fs.WindowsNativeDispatcher$FirstFile)>", m ->
                fillParam(m, 1)
        );
        // <sun.nio.fs.WindowsNativeDispatcher: void GetVolumeInformation0(long,VolumeInformation)>
        register("<sun.nio.fs.WindowsNativeDispatcher: void GetVolumeInformation0(long,sun.nio.fs.WindowsNativeDispatcher$VolumeInformation)>", m ->
                fillParam(m, 1)
        );
        // <java.lang.StackTraceElement: void initStackTraceElement(StackTraceElement,StackFrameInfo)>
        register("<java.lang.StackTraceElement: void initStackTraceElement(java.lang.StackTraceElement,java.lang.StackFrameInfo)>", m ->
                fillParam(m, 0)
        );
        registerOld("<java.lang.StackTraceElement: void initStackTraceElements(java.lang.StackTraceElement[],java.lang.Throwable)>", m ->
                fillParam(m, 0)
        );
        // <java.lang.StackTraceElement: void initStackTraceElements(StackTraceElement[],java.lang.Object,int)>
        register("<java.lang.StackTraceElement: void initStackTraceElements(java.lang.StackTraceElement[],java.lang.Object,int)>", m ->
                fillParam(m, 0)
        );

        // --------------------------------------------------------------------
        // java.net
        // --------------------------------------------------------------------
        // The native also sets the name that was looked up.
        register("<java.net.Inet4AddressImpl: java.net.InetAddress[] lookupAllHostAddr(java.lang.String)>", m ->
                allocateAddresses(m, List.of(
                        "<java.net.Inet4Address: void <init>(java.lang.String,byte[])>"))
        );
        register("<java.net.Inet6AddressImpl: java.net.InetAddress[] lookupAllHostAddr(java.lang.String,int)>", m ->
                allocateAddresses(m, List.of(
                        "<java.net.Inet4Address: void <init>(java.lang.String,byte[])>",
                        "<java.net.Inet6Address: void <init>(java.lang.String,byte[])>"))
        );
        // --------------------------------------------------------------------
        // java.lang.String
        // --------------------------------------------------------------------
        // <java.lang.String: java.lang.String intern()>
        register("<java.lang.String: java.lang.String intern()>", m -> {
            IRBuildHelper helper = new IRBuildHelper(m);
            return helper.build(List.of(
                    new Copy(helper.getReturnVar(), helper.getThisVar()),
                    helper.newReturn()));
        });

        // --------------------------------------------------------------------
        // java.lang.Object
        // --------------------------------------------------------------------
        // <java.lang.Object: java.lang.Object clone()>
        // TODO: could throw CloneNotSupportedException
        // TODO: should check if the object is Cloneable.
        // TODO: should return a clone of the heap allocation (not
        //  identity). The behaviour implemented here is based on Soot.
        register("<java.lang.Object: java.lang.Object clone()>", m -> {
            IRBuildHelper helper = new IRBuildHelper(m);
            List<Stmt> stmts = new ArrayList<>();
            stmts.add(new Copy(helper.getReturnVar(), helper.getThisVar()));
            stmts.add(helper.newReturn());
            return helper.build(stmts);
        });

        // --------------------------------------------------------------------
        // Natives whose results code of the libraries uses
        // --------------------------------------------------------------------
        for (String sig : List.of(
                // the owner of a file and its alternate streams
                "<sun.nio.fs.WindowsNativeDispatcher: java.lang.String ConvertSidToStringSid(long)>",
                "<sun.nio.fs.WindowsNativeDispatcher: java.lang.String FindNextStream0(long)>",
                // Files.probeContentType
                "<sun.nio.fs.RegistryFileTypeDetector: java.lang.String queryStringValue(long,long)>",
                // Package
                "<jdk.internal.loader.BootLoader: java.lang.String getSystemPackageLocation(java.lang.String)>",
                // annotations
                "<jdk.internal.reflect.ConstantPool: java.lang.String getUTF8At0(java.lang.Object,int)>",
                "<sun.management.VMManagementImpl: java.lang.String getVersion0()>",
                "<jdk.jfr.internal.JVM: java.lang.String getPid()>",
                "<jdk.jfr.internal.JVM: java.lang.String getDumpPath()>")) {
            register(sig, m -> allocate(m, typeSystem.stringType()));
        }
        for (String sig : List.of(
                "<jdk.internal.loader.BootLoader: java.lang.String[] getSystemPackageNames()>",
                "<jdk.internal.misc.VM: java.lang.String[] getRuntimeArguments()>")) {
            register(sig, m -> allocateArray(m, typeSystem.stringType()));
        }
        for (String sig : List.of(
                "<java.lang.Class: byte[] getRawAnnotations()>",
                "<java.lang.Class: byte[] getRawTypeAnnotations()>",
                "<java.lang.reflect.Executable: byte[] getTypeAnnotationBytes0()>",
                "<java.lang.reflect.Field: byte[] getTypeAnnotationBytes0()>",
                "<java.net.NetworkInterface: byte[] getMacAddr0(byte[],java.lang.String,int)>",
                "<sun.nio.ch.UnixDomainSockets: byte[] localAddress0(java.io.FileDescriptor)>",
                "<jdk.jfr.internal.JVM: long[] setMethodTraceFilters(java.lang.String[],java.lang.String[],java.lang.String[],int[])>",
                "<jdk.jfr.internal.JVM: long[] drainStaleMethodTracerIds()>")) {
            register(sig, m -> allocateArray(m, ((ArrayType) m.getReturnType()).elementType()));
        }
        register("<java.lang.Class: jdk.internal.reflect.ConstantPool getConstantPool()>", m ->
                allocate(m, (ClassType) m.getReturnType())
        );
        for (String sig : List.of(
                "<sun.nio.fs.WindowsNativeDispatcher: void FindFirstStream0(long,sun.nio.fs.WindowsNativeDispatcher$FirstStream)>",
                "<sun.nio.fs.WindowsNativeDispatcher: void LookupAccountSid0(long,sun.nio.fs.WindowsNativeDispatcher$Account)>")) {
            register(sig, m -> fillParam(m, 1));
        }
        for (String sig : List.of(
                "<java.net.NetworkInterface: java.net.NetworkInterface[] getAll()>",
                "<java.net.NetworkInterface: java.net.NetworkInterface getByName0(java.lang.String)>",
                "<java.net.NetworkInterface: java.net.NetworkInterface getByIndex0(int)>",
                "<java.net.NetworkInterface: java.net.NetworkInterface getByInetAddress0(java.net.InetAddress)>")) {
            register(sig, List.of("<java.net.NetworkInterface: java.net.NetworkInterface parent>",
                    "<java.net.InterfaceAddress: java.net.Inet4Address broadcast>"), this::networkInterface);
        }
        for (String sig : List.of(
                "<sun.nio.ch.Net: java.net.InetAddress localInetAddress(java.io.FileDescriptor)>",
                "<sun.nio.ch.Net: java.net.InetAddress remoteInetAddress(java.io.FileDescriptor)>")) {
            register(sig, m -> {
                NativeBody body = new NativeBody(m);
                for (String constructor : ADDRESSES) {
                    body.copy(body.helper.getReturnVar(), body.make(constructor));
                }
                return body.build();
            });
        }
        register("<sun.nio.ch.Net: int accept(java.io.FileDescriptor,java.io.FileDescriptor,java.net.InetSocketAddress[])>", m -> {
            NativeBody body = new NativeBody(m);
            for (String constructor : ADDRESSES) {
                body.store(body.helper.getParam(2), body.make(
                        "<java.net.InetSocketAddress: void <init>(java.net.InetAddress,int)>",
                        body.make(constructor), null));
            }
            return body.build();
        });
        register("<sun.nio.ch.UnixDomainSockets: int accept0(java.io.FileDescriptor,java.io.FileDescriptor,java.lang.Object[])>", m -> {
            NativeBody body = new NativeBody(m);
            body.store(body.helper.getParam(2), body.array(typeSystem.getArrayType(ByteType.BYTE, 1)));
            return body.build();
        });
        register("<sun.net.spi.DefaultProxySelector: java.net.Proxy[] getSystemProxies(java.lang.String,java.lang.String)>", m -> {
            NativeBody body = new NativeBody(m);
            Var address = body.call(
                    "<java.net.InetSocketAddress: java.net.InetSocketAddress createUnresolved(java.lang.String,int)>",
                    body.helper.getParam(1), null);
            Var array = body.array((ArrayType) m.getReturnType());
            for (String type : List.of("HTTP", "SOCKS")) {
                body.store(array, body.make(
                        "<java.net.Proxy: void <init>(java.net.Proxy$Type,java.net.SocketAddress)>",
                        body.load("<java.net.Proxy$Type: java.net.Proxy$Type " + type + ">"), address));
            }
            body.store(array, body.load("<java.net.Proxy: java.net.Proxy NO_PROXY>"));
            body.copy(body.helper.getReturnVar(), array);
            return body.build();
        });
        for (String sig : List.of(
                "<jdk.internal.perf.Perf: java.nio.ByteBuffer createLong(java.lang.String,int,int,long)>",
                "<jdk.internal.perf.Perf: java.nio.ByteBuffer createByteArray(java.lang.String,int,int,byte[],int)>",
                "<jdk.internal.jimage.NativeImageBuffer: java.nio.ByteBuffer getNativeMap(java.lang.String)>")) {
            register(sig, List.of("<java.nio.DirectByteBuffer: void <init>(long,long)>"), m -> {
                NativeBody body = new NativeBody(m);
                body.copy(body.helper.getReturnVar(),
                        body.make("<java.nio.DirectByteBuffer: void <init>(long,long)>", null, null));
                return body.build();
            });
        }
        for (String sig : List.of(
                "<sun.management.MemoryImpl: java.lang.management.MemoryUsage getMemoryUsage0(boolean)>",
                "<sun.management.MemoryPoolImpl: java.lang.management.MemoryUsage getUsage0()>",
                "<sun.management.MemoryPoolImpl: java.lang.management.MemoryUsage getPeakUsage0()>",
                "<sun.management.MemoryPoolImpl: java.lang.management.MemoryUsage getCollectionUsage0()>")) {
            register(sig, m -> {
                NativeBody body = new NativeBody(m);
                body.copy(body.helper.getReturnVar(), body.make(MEMORY_USAGE, null, null, null, null));
                return body.build();
            });
        }
        String memoryManager = "<sun.management.ManagementFactoryHelper: java.lang.management.MemoryManagerMXBean createMemoryManager(java.lang.String)>";
        String collector = "<sun.management.ManagementFactoryHelper: java.lang.management.GarbageCollectorMXBean createGarbageCollector(java.lang.String,java.lang.String)>";
        // the collector of the module jdk.management, if it is analysed
        String extendedCollector = "<com.sun.management.internal.GarbageCollectorExtImpl: java.lang.management.GarbageCollectorMXBean createGarbageCollector(java.lang.String,java.lang.String)>";
        for (String sig : List.of(
                "<sun.management.MemoryImpl: java.lang.management.MemoryManagerMXBean[] getMemoryManagers0()>",
                "<sun.management.MemoryPoolImpl: java.lang.management.MemoryManagerMXBean[] getMemoryManagers0()>")) {
            register(sig, List.of(memoryManager, collector), m -> {
                NativeBody body = new NativeBody(m);
                Var array = body.array((ArrayType) m.getReturnType());
                body.store(array, body.call(memoryManager, body.string()));
                for (String factory : List.of(collector, extendedCollector)) {
                    if (hierarchy.getJREClass(StringReps.getClassNameOf(factory)) != null) {
                        body.store(array, body.call(factory, body.string(), body.string()));
                    }
                }
                body.copy(body.helper.getReturnVar(), array);
                return body.build();
            });
        }
        String memoryPool = "<sun.management.ManagementFactoryHelper: java.lang.management.MemoryPoolMXBean createMemoryPool(java.lang.String,boolean,long,long)>";
        for (String sig : List.of(
                "<sun.management.MemoryImpl: java.lang.management.MemoryPoolMXBean[] getMemoryPools0()>",
                "<sun.management.MemoryManagerImpl: java.lang.management.MemoryPoolMXBean[] getMemoryPools0()>")) {
            register(sig, List.of(memoryPool), m -> {
                NativeBody body = new NativeBody(m);
                Var array = body.array((ArrayType) m.getReturnType());
                body.store(array, body.call(memoryPool, body.string(), null, null, null));
                body.copy(body.helper.getReturnVar(), array);
                return body.build();
            });
        }
        String threadInfo = "<java.lang.management.ThreadInfo: void <init>(java.lang.Thread,int,java.lang.Object,java.lang.Thread,"
                + "long,long,long,long,java.lang.StackTraceElement[],java.lang.Object[],int[],java.lang.Object[])>";
        register("<sun.management.ThreadImpl: java.lang.management.ThreadInfo[] dumpThreads0(long[],boolean,boolean,int)>",
                List.of(threadInfo), m -> {
                    NativeBody body = new NativeBody(m);
                    Var thread = body.call("<java.lang.Thread: java.lang.Thread currentThread()>");
                    // what a thread locks: the constructor takes its class and
                    // its hash code only
                    Var lock = body.make("<java.lang.Object: void <init>()>");
                    ClassType element = libraryType("java.lang.StackTraceElement");
                    Var frame = body.make(element);
                    storeStrings(m, body.helper, frame, element, body.stmts);
                    Var frames = body.array(typeSystem.getArrayType(element, 1));
                    body.store(frames, frame);
                    Var locks = body.array(typeSystem.getArrayType(typeSystem.objectType(), 1));
                    body.store(locks, lock);
                    Var array = body.array((ArrayType) m.getReturnType());
                    body.store(array, body.make(threadInfo, thread, null, lock, thread, null, null, null, null,
                            frames, locks, body.array(typeSystem.getArrayType(IntType.INT, 1)), locks));
                    body.copy(body.helper.getReturnVar(), array);
                    return body.build();
                });

        // natives of modules that other Java versions do not have or do
        // without, so that the members below are only those of Java 25
        if (javaVersion >= CHECKED_VERSION) {
            initManagementModels();
            initSecurityModels();
            initDesktopModels();
            initFlightRecorderModels();
        }

        // --------------------------------------------------------------------
        // java.lang.ref.Reference
        // --------------------------------------------------------------------
        // <java.lang.ref.Reference: java.lang.Object get0()>
        register("<java.lang.ref.Reference: java.lang.Object get0()>", m -> {
            IRBuildHelper helper = new IRBuildHelper(m);
            JField referent = libraryField("<java.lang.ref.Reference: java.lang.Object referent>");
            return helper.build(List.of(
                    new LoadField(helper.getReturnVar(),
                            new InstanceFieldAccess(referent.getRef(), helper.getThisVar())),
                    helper.newReturn()));
        });

        // --------------------------------------------------------------------
        // java.lang.ref.Finalizer
        // --------------------------------------------------------------------
        // <java.lang.ref.Finalizer: void invokeFinalizeMethod(java.lang.Object)>
        //
        // Indirect invocations of finalize methods from java.lang.ref.Finalizer.
        // Object.finalize is a protected method, so it cannot be directly
        // invoked. Finalizer uses an indirection via native code to
        // circumvent this. This rule implements this indirection.
        // This API is deprecated since Java 7.
        if (javaVersion <= 6) {
            register("<java.lang.ref.Finalizer: void invokeFinalizeMethod(java.lang.Object)>", m ->
                    invokeVirtualMethod(m, "<java.lang.Object: void finalize()>",
                            b -> b.getParam(0), b -> null)
            );
        }

        // --------------------------------------------------------------------
        // java.lang.System
        // --------------------------------------------------------------------
        // <java.lang.System: void arraycopy(java.lang.Object,int,java.lang.Object,int,int)>
        register("<java.lang.System: void arraycopy(java.lang.Object,int,java.lang.Object,int,int)>", m -> {
            IRBuildHelper helper = new IRBuildHelper(m);
            Var src = helper.getParam(0);
            Var dest = helper.getParam(2);
            Type objType = typeSystem.objectType();
            Type arrayType = typeSystem.getArrayType(objType, 1);
            Var srcArray = helper.newTempVar(arrayType);
            Var destArray = helper.newTempVar(arrayType);
            // Here the index is just a placeholder for array access.
            // It does not correctly model the semantics of arraycopy,
            // but it is sufficient for flow-insensitive pointer analysis.
            Var index = helper.getParam(1);
            Var temp = helper.newTempVar(objType);
            // src/dest may point to non-array objects due to imprecision
            // of pointer analysis, thus we add cast statements to filter
            // out load/store operations on non-array objects.
            List<Stmt> stmts = new ArrayList<>();
            stmts.add(new Cast(srcArray, new CastExp(src, arrayType), true));
            stmts.add(new Cast(destArray, new CastExp(dest, arrayType), true));
            stmts.add(new LoadArray(temp, new ArrayAccess(srcArray, index)));
            stmts.add(new StoreArray(new ArrayAccess(destArray, index), temp));
            stmts.add(helper.newReturn());
            return helper.build(stmts);
        });

        // <java.lang.System: void setIn0(java.io.InputStream)>
        register("<java.lang.System: void setIn0(java.io.InputStream)>", m ->
                storeStaticField(m,
                        "<java.lang.System: java.io.InputStream in>",
                        b -> b.getParam(0))
        );

        // <java.lang.System: void setOut0(java.io.PrintStream)>
        register("<java.lang.System: void setOut0(java.io.PrintStream)>", m ->
                storeStaticField(m,
                        "<java.lang.System:java.io.PrintStream out>",
                        b -> b.getParam(0))
        );

        // <java.lang.System: void setErr0(java.io.PrintStream)>
        register("<java.lang.System: void setErr0(java.io.PrintStream)>", m ->
                storeStaticField(m,
                        "<java.lang.System: java.io.PrintStream err>",
                        b -> b.getParam(0))
        );

        // --------------------------------------------------------------------
        // java.lang.Thread
        // --------------------------------------------------------------------
        // <java.lang.Thread: void start[0]()>
        // Redirect calls to Thread.start() to Thread.run() and what the
        // virtual machine calls after it.
        // Before Java 5, Thread.start() itself is native. Since Java 5,
        // start() is written in Java which calls native method start0().
        final String start = javaVersion <= 4
                ? "<java.lang.Thread: void start()>"
                : "<java.lang.Thread: void start0()>";
        register(start, this::startThread);

        // <java.lang.Thread: java.lang.Thread currentCarrierThread()>
        register("<java.lang.Thread: java.lang.Thread currentCarrierThread()>", m -> {
            IRBuildHelper helper = new IRBuildHelper(m);
            return helper.build(List.of(
                    invokeCurrentThread(m, helper.getReturnVar()),
                    helper.newReturn()));
        });

        // <java.lang.Thread: java.lang.Thread[] getThreads()>
        // The array is only known to hold the current thread.
        register("<java.lang.Thread: java.lang.Thread[] getThreads()>", m -> {
            IRBuildHelper helper = new IRBuildHelper(m);
            Var i = helper.newTempVar(IntType.INT);
            Var thread = helper.newTempVar(typeSystem.getClassType(ClassNames.THREAD));
            return helper.build(List.of(
                    new New(m, helper.getReturnVar(),
                            new NewArray((ArrayType) m.getReturnType(), i)),
                    invokeCurrentThread(m, thread),
                    new StoreArray(new ArrayAccess(helper.getReturnVar(), i), thread),
                    helper.newReturn()));
        });

        // <java.lang.Thread: java.lang.Object getStackTrace0()>
        // <java.lang.Thread: java.lang.StackTraceElement[][] dumpThreads(java.lang.Thread[])>
        register("<java.lang.Thread: java.lang.Object getStackTrace0()>", m ->
                allocateFilledArray(m, libraryType("java.lang.StackTraceElement"), 1)
        );
        register("<java.lang.Thread: java.lang.StackTraceElement[][] dumpThreads(java.lang.Thread[])>", m ->
                allocateFilledArray(m, libraryType("java.lang.StackTraceElement"), 2)
        );

        // --------------------------------------------------------------------
        // java.io.FileSystem
        // --------------------------------------------------------------------
        final List<String> concreteFileSystems = List.of(
                "java.io.UnixFileSystem",
                "java.io.WinNTFileSystem",
                "java.io.Win32FileSystem"
        );
        String fsName = concreteFileSystems.stream()
                .filter(s -> hierarchy.getJREClass(s) != null)
                .findFirst()
                .orElse(null);
        if (fsName != null) {
            // <java.io.FileSystem: java.io.FileSystem getFileSystem()>
            // This API is deprecated since Java 7.
            // TODO: ideally, this method should return the same EnvObj across
            //  multiple invocations. A possible solution is to use a flag
            //  to mark these native-related allocation sites, so that
            //  HeapModel can recognize them and convert them to EnvObj.
            if (javaVersion <= 6) {
                register("<java.io.FileSystem: java.io.FileSystem getFileSystem()>", m ->
                        allocateObject(m, "<" + fsName + ": void <init>()>",
                                b -> List.of())
                );
            }

            // <java.io.*FileSystem: java.lang.String[] list(java.io.File)>
            registerOld("<" + fsName + ": java.lang.String[] list(java.io.File)>", m -> {
                IRBuildHelper helper = new IRBuildHelper(m);
                ClassType string = typeSystem.stringType();
                ArrayType stringArray = typeSystem.getArrayType(string, 1);
                Var str = helper.newTempVar(string);
                Var arr = helper.getReturnVar();
                // here n is just a placeholder of array-related statements,
                // thus is value is irrelevant.
                Var n = helper.newTempVar(IntType.INT);
                List<Stmt> stmts = new ArrayList<>();
                stmts.add(new New(m, str, new NewInstance(string)));
                stmts.add(new New(m, arr, new NewArray(stringArray, n)));
                stmts.add(new StoreArray(new ArrayAccess(arr, n), str));
                stmts.add(helper.newReturn());
                return helper.build(stmts);
            });
        } else {
            logger.warn("Cannot find implementation of FileSystem");
        }

        // --------------------------------------------------------------------
        // java.security.AccessController
        // --------------------------------------------------------------------
        // The run methods of privileged actions are invoked through the
        // AccessController.doPrivileged method. This introduces an
        // indirection via native code that needs to be simulated in a pointer
        // analysis.
        //
        // Call from an invocation of doPrivileged to an implementation of the
        // PrivilegedAction.run method that will be indirectly invoked.
        //
        // The first parameter of a doPrivileged invocation (a
        // PrivilegedAction) is assigned to the 'this' variable of 'run()'
        // method invocation.
        //
        // The return variable of the 'run()' method of a privileged action is
        // assigned to the return result of the doPrivileged method
        // invocation.
        //
        // TODO for PrivilegedExceptionAction, catch exceptions and wrap them
        //  in a PrivilegedActionException.
        // <java.security.AccessController: java.lang.Object doPrivileged(java.security.PrivilegedAction)>
        registerOld("<java.security.AccessController: java.lang.Object doPrivileged(java.security.PrivilegedAction)>", m ->
                invokeVirtualMethod(m,
                        "<java.security.PrivilegedAction: java.lang.Object run()>",
                        b -> b.getParam(0), IRBuildHelper::getReturnVar)
        );

        // <java.security.AccessController: java.lang.Object doPrivileged(java.security.PrivilegedAction,java.security.AccessControlContext)>
        registerOld("<java.security.AccessController: java.lang.Object doPrivileged(java.security.PrivilegedAction,java.security.AccessControlContext)>", m ->
                invokeVirtualMethod(m,
                        "<java.security.PrivilegedAction: java.lang.Object run()>",
                        b -> b.getParam(0), IRBuildHelper::getReturnVar)
        );

        // <java.security.AccessController: java.lang.Object doPrivileged(java.security.PrivilegedExceptionAction)>
        registerOld("<java.security.AccessController: java.lang.Object doPrivileged(java.security.PrivilegedExceptionAction)>", m ->
                invokeVirtualMethod(m,
                        "<java.security.PrivilegedExceptionAction: java.lang.Object run()>",
                        b -> b.getParam(0), IRBuildHelper::getReturnVar)
        );

        // <java.security.AccessController: java.lang.Object doPrivileged(java.security.PrivilegedExceptionAction,java.security.AccessControlContext)>
        registerOld("<java.security.AccessController: java.lang.Object doPrivileged(java.security.PrivilegedExceptionAction,java.security.AccessControlContext)>", m ->
                invokeVirtualMethod(m,
                        "<java.security.PrivilegedExceptionAction: java.lang.Object run()>",
                        b -> b.getParam(0), IRBuildHelper::getReturnVar)
        );

        // <java.security.AccessController: java.security.AccessControlContext getStackAccessControlContext()>
        registerOld("<java.security.AccessController: java.security.AccessControlContext getStackAccessControlContext()>", m ->
                allocateObject(m, "<java.security.AccessControlContext: void <init>(java.security.ProtectionDomain[],boolean)>", b -> {
                    Var context = b.newTempVar(typeSystem.getArrayType(
                            typeSystem.getClassType("java.security.ProtectionDomain"), 1));
                    Var isPrivileged = b.newTempVar(BooleanType.BOOLEAN);
                    return List.of(context, isPrivileged);
                }));

        // --------------------------------------------------------------------
        // sun.misc.Perf
        // --------------------------------------------------------------------
        // <sun.misc.Perf: java.nio.ByteBuffer createLong(java.lang.String,int,int,long)>
        register("<sun.misc.Perf: java.nio.ByteBuffer createLong(java.lang.String,int,int,long)>", m ->
                allocateObject(m, "<java.nio.DirectByteBuffer: void <init>(int)>",
                        b -> Collections.singletonList(b.getParam(2)))
        );

        // --------------------------------------------------------------------
        // sun.misc.Unsafe
        // --------------------------------------------------------------------
        // Currently, we only model Unsafe operations on arrays.
        // Generic model for Unsafe.put/get is impossible here due to
        // strong typing of ArrayAccess. It can be modeled in Plugin system.
        Type objArrayType = typeSystem.getArrayType(
                typeSystem.objectType(), 1);
        // <sun.misc.Unsafe: boolean compareAndSwapObject(java.lang.Object,long,java.lang.Object,java.lang.Object)>
        registerOld("<sun.misc.Unsafe: boolean compareAndSwapObject(java.lang.Object,long,java.lang.Object,java.lang.Object)>", m -> {
            IRBuildHelper helper = new IRBuildHelper(m);
            Var array = helper.newTempVar(objArrayType);
            Var i = helper.newTempVar(IntType.INT);
            List<Stmt> stmts = List.of(
                    new Cast(array, new CastExp(helper.getParam(0), objArrayType), true),
                    new StoreArray(new ArrayAccess(array, i), helper.getParam(3)),
                    helper.newReturn()
            );
            return helper.build(stmts);
        });

        Function<JMethod, IR> unsafePut = m -> {
            IRBuildHelper helper = new IRBuildHelper(m);
            Var array = helper.newTempVar(objArrayType);
            Var i = helper.newTempVar(IntType.INT);
            List<Stmt> stmts = List.of(
                    new Cast(array, new CastExp(helper.getParam(0), objArrayType), true),
                    new StoreArray(new ArrayAccess(array, i), helper.getParam(2)),
                    helper.newReturn()
            );
            return helper.build(stmts);
        };
        // <sun.misc.Unsafe: void putObject(java.lang.Object,long,java.lang.Object)>
        registerOld("<sun.misc.Unsafe: void putObject(java.lang.Object,long,java.lang.Object)>", unsafePut);

        // <sun.misc.Unsafe: void putObject(java.lang.Object,int,java.lang.Object)>
        registerOld("<sun.misc.Unsafe: void putObject(java.lang.Object,int,java.lang.Object)>", unsafePut);

        // <sun.misc.Unsafe: void putObjectVolatile(java.lang.Object,long,java.lang.Object)>
        registerOld("<sun.misc.Unsafe: void putObjectVolatile(java.lang.Object,long,java.lang.Object)>", unsafePut);

        // <sun.misc.Unsafe: void putOrderedObject(java.lang.Object,long,java.lang.Object)>
        registerOld("<sun.misc.Unsafe: void putOrderedObject(java.lang.Object,long,java.lang.Object)>", unsafePut);

        Function<JMethod, IR> unsafeGet = m -> {
            IRBuildHelper helper = new IRBuildHelper(m);
            Var array = helper.newTempVar(objArrayType);
            Var i = helper.newTempVar(IntType.INT);
            List<Stmt> stmts = List.of(
                    new Cast(array, new CastExp(helper.getParam(0), objArrayType), true),
                    new LoadArray(helper.getReturnVar(), new ArrayAccess(array, i)),
                    helper.newReturn()
            );
            return helper.build(stmts);
        };

        // <sun.misc.Unsafe: java.lang.Object getObjectVolatile(java.lang.Object,long)>
        registerOld("<sun.misc.Unsafe: java.lang.Object getObjectVolatile(java.lang.Object,long)>", unsafeGet);

        // <sun.misc.Unsafe: java.lang.Object getObject(java.lang.Object,long)>
        registerOld("<sun.misc.Unsafe: java.lang.Object getObject(java.lang.Object,long)>", unsafeGet);

        // <sun.misc.Unsafe: java.lang.Object getObject(java.lang.Object,int)>
        registerOld("<sun.misc.Unsafe: java.lang.Object getObject(java.lang.Object,int)>", unsafeGet);
    }

    private void initManagementModels() {
        // the locks are no objects of the program: what the JDK does with one
        // is to take its class and its hash code
        register("<jdk.internal.vm.ThreadSnapshot: jdk.internal.vm.ThreadSnapshot create(java.lang.Thread)>", m -> {
            NativeBody body = new NativeBody(m);
            ClassType element = libraryType("java.lang.StackTraceElement");
            Var snapshot = body.make("<jdk.internal.vm.ThreadSnapshot: void <init>()>");
            Var frame = body.make(element);
            storeStrings(m, body.helper, frame, element, body.stmts);
            Var frames = body.array(typeSystem.getArrayType(element, 1));
            body.store(frames, frame);
            Var lock = body.make("<java.lang.Object: void <init>()>");
            Var held = body.make("<jdk.internal.vm.ThreadSnapshot$ThreadLock: void <init>()>");
            body.set(held, "<jdk.internal.vm.ThreadSnapshot$ThreadLock: java.lang.Object obj>", lock);
            Var locks = body.array(typeSystem.getArrayType(held.getType(), 1));
            body.store(locks, held);
            Var thread = body.call("<java.lang.Thread: java.lang.Thread currentThread()>");
            body.set(snapshot, "<jdk.internal.vm.ThreadSnapshot: java.lang.String name>", body.string());
            body.set(snapshot, "<jdk.internal.vm.ThreadSnapshot: java.lang.Thread carrierThread>", thread);
            body.set(snapshot, "<jdk.internal.vm.ThreadSnapshot: java.lang.StackTraceElement[] stackTrace>", frames);
            body.set(snapshot, "<jdk.internal.vm.ThreadSnapshot: jdk.internal.vm.ThreadSnapshot$ThreadLock[] locks>", locks);
            body.set(snapshot, "<jdk.internal.vm.ThreadSnapshot: java.lang.Object blockerObject>", lock);
            body.set(snapshot, "<jdk.internal.vm.ThreadSnapshot: java.lang.Thread parkBlockerOwner>", thread);
            body.copy(body.helper.getReturnVar(), snapshot);
            return body.build();
        });
        register("<com.sun.management.internal.DiagnosticCommandImpl: com.sun.management.internal.DiagnosticCommandInfo[] getDiagnosticCommandInfo(java.lang.String[])>", m -> {
            NativeBody body = new NativeBody(m);
            Var argument = body.make(
                    "<com.sun.management.internal.DiagnosticCommandArgumentInfo: void <init>(java.lang.String,java.lang.String,java.lang.String,java.lang.String,boolean,boolean,boolean,int)>",
                    body.string(), body.string(), body.string(), body.string(), null, null, null, null);
            Var arguments = body.array(typeSystem.getArrayType(argument.getType(), 1));
            body.store(arguments, argument);
            Var array = body.array((ArrayType) m.getReturnType());
            body.store(array, body.make(
                    "<com.sun.management.internal.DiagnosticCommandInfo: void <init>(java.lang.String,java.lang.String,java.lang.String,boolean,java.util.List)>",
                    body.string(), body.string(), body.string(), null,
                    body.call("<java.util.Arrays: java.util.List asList(java.lang.Object[])>", arguments)));
            body.copy(body.helper.getReturnVar(), array);
            return body.build();
        });
        register("<com.sun.management.internal.GcInfoBuilder: void fillGcAttributeInfo(java.lang.management.GarbageCollectorMXBean,int,java.lang.String[],char[],java.lang.String[])>", m -> {
            NativeBody body = new NativeBody(m);
            body.store(body.helper.getParam(2), body.string());
            body.store(body.helper.getParam(4), body.string());
            return body.build();
        });
        register("<com.sun.management.internal.GcInfoBuilder: com.sun.management.GcInfo getLastGcInfo0(java.lang.management.GarbageCollectorMXBean,int,java.lang.Object[],char[],java.lang.management.MemoryUsage[],java.lang.management.MemoryUsage[])>", m -> {
            NativeBody body = new NativeBody(m);
            IRBuildHelper helper = body.helper;
            for (String wrapper : WRAPPERS) {
                body.store(helper.getParam(2), body.make(wrapper, (Var) null));
            }
            body.store(helper.getParam(4), body.make(MEMORY_USAGE, null, null, null, null));
            body.store(helper.getParam(5), body.make(MEMORY_USAGE, null, null, null, null));
            body.copy(helper.getReturnVar(), body.make(
                    "<com.sun.management.GcInfo: void <init>(com.sun.management.internal.GcInfoBuilder,long,long,long,java.lang.management.MemoryUsage[],java.lang.management.MemoryUsage[],java.lang.Object[])>",
                    helper.getThisVar(), null, null, null, helper.getParam(4), helper.getParam(5), helper.getParam(2)));
            return body.build();
        });
        register("<com.sun.management.internal.Flag: int getFlags(java.lang.String[],com.sun.management.internal.Flag[],int)>", m -> {
            NativeBody body = new NativeBody(m);
            List<Var> values = new ArrayList<>();
            values.add(body.string());
            WRAPPERS.forEach(wrapper -> values.add(body.make(wrapper, (Var) null)));
            Var origin = body.load("<com.sun.management.VMOption$Origin: com.sun.management.VMOption$Origin DEFAULT>");
            for (Var value : values) {
                body.store(body.helper.getParam(1), body.make(
                        "<com.sun.management.internal.Flag: void <init>(java.lang.String,java.lang.Object,boolean,boolean,com.sun.management.VMOption$Origin)>",
                        body.string(), value, null, null, origin));
            }
            return body.build();
        });
    }

    private void initSecurityModels() {
        String publicKey = "<sun.security.mscapi.CPublicKey: sun.security.mscapi.CPublicKey of(java.lang.String,long,long,int)>";
        for (String sig : List.of(
                "<sun.security.mscapi.CSignature: sun.security.mscapi.CPublicKey importPublicKey(java.lang.String,byte[],int)>",
                "<sun.security.mscapi.CSignature: sun.security.mscapi.CPublicKey importECPublicKey(java.lang.String,byte[],int)>")) {
            register(sig, m -> {
                NativeBody body = new NativeBody(m);
                body.copy(body.helper.getReturnVar(),
                        body.call(publicKey, body.helper.getParam(0), null, null, null));
                return body.build();
            });
        }
        register("<sun.security.mscapi.CKeyPairGenerator$RSA: sun.security.mscapi.CKeyPair generateCKeyPair(java.lang.String,int,java.lang.String)>", m -> {
            NativeBody body = new NativeBody(m);
            body.copy(body.helper.getReturnVar(), body.make(
                    "<sun.security.mscapi.CKeyPair: void <init>(java.lang.String,long,long,int)>",
                    body.helper.getParam(0), null, null, null));
            return body.build();
        });
        register("<sun.security.mscapi.CKeyStore: sun.security.mscapi.CPrivateKey storePrivateKey(java.lang.String,byte[],java.lang.String,int)>", m -> {
            NativeBody body = new NativeBody(m);
            body.copy(body.helper.getReturnVar(), body.call(
                    "<sun.security.mscapi.CPrivateKey: sun.security.mscapi.CPrivateKey of(java.lang.String,long,long,int)>",
                    body.helper.getParam(0), null, null, null));
            return body.build();
        });
        // calls back with each certificate and key of the store
        register("<sun.security.mscapi.CKeyStore: void loadKeysOrCertificateChains(java.lang.String,int)>", m -> {
            NativeBody body = new NativeBody(m);
            Var store = body.helper.getThisVar();
            Var alias = body.string();
            Var chain = body.make("<java.util.ArrayList: void <init>()>");
            body.invoke("<sun.security.mscapi.CKeyStore: void generateCertificate(byte[],java.util.Collection)>",
                    store, body.array(typeSystem.getArrayType(ByteType.BYTE, 1)), chain);
            body.invoke("<sun.security.mscapi.CKeyStore: void generateCertificateChain(java.lang.String,java.util.Collection)>",
                    store, alias, chain);
            body.invoke("<sun.security.mscapi.CKeyStore: void generateKeyAndCertificateChain(boolean,java.lang.String,long,long,int,java.util.Collection)>",
                    store, null, alias, null, null, null, chain);
            return body.build();
        });
        register("<sun.security.krb5.Credentials: sun.security.krb5.Credentials acquireDefaultNativeCreds(int[])>", m -> {
            NativeBody body = new NativeBody(m);
            ArrayType bytes = typeSystem.getArrayType(ByteType.BYTE, 1);
            Var ticket = body.make("<sun.security.krb5.internal.Ticket: void <init>(byte[])>", body.array(bytes));
            Var names = body.array(typeSystem.getArrayType(typeSystem.stringType(), 1));
            body.store(names, body.string());
            Var principal = body.make(
                    "<sun.security.krb5.PrincipalName: void <init>(java.lang.String[],java.lang.String)>",
                    names, body.string());
            Var key = body.make("<sun.security.krb5.EncryptionKey: void <init>(int,byte[])>", null, body.array(bytes));
            Var flags = body.make("<sun.security.krb5.internal.TicketFlags: void <init>(int,byte[])>", null, body.array(bytes));
            Var time = body.make("<sun.security.krb5.internal.KerberosTime: void <init>(java.lang.String)>", body.string());
            body.copy(body.helper.getReturnVar(), body.make(
                    "<sun.security.krb5.Credentials: void <init>(sun.security.krb5.internal.Ticket,"
                            + "sun.security.krb5.PrincipalName,sun.security.krb5.PrincipalName,"
                            + "sun.security.krb5.PrincipalName,sun.security.krb5.PrincipalName,"
                            + "sun.security.krb5.EncryptionKey,sun.security.krb5.internal.TicketFlags,"
                            + "sun.security.krb5.internal.KerberosTime,sun.security.krb5.internal.KerberosTime,"
                            + "sun.security.krb5.internal.KerberosTime,sun.security.krb5.internal.KerberosTime,"
                            + "sun.security.krb5.internal.HostAddresses)>",
                    ticket, principal, principal, principal, principal, key, flags, time, time, time, time, null));
            return body.build();
        });
    }

    private void initDesktopModels() {
        // plain values: their fields are no objects
        for (String sig : List.of(
                "<sun.awt.Win32GraphicsConfig: java.awt.Rectangle getBounds(int)>",
                "<sun.awt.windows.WWindowPeer: java.awt.Dimension getNativeWindowSize()>",
                "<sun.awt.windows.WComponentPeer: java.awt.Point getLocationOnScreen()>",
                "<sun.awt.windows.WToolkit: java.awt.Insets getScreenInsets(int)>")) {
            register(sig, m -> allocate(m, libraryType(m.getReturnType().getName())));
        }
        String displayMode = "<java.awt.DisplayMode: void <init>(int,int,int,int)>";
        for (String sig : List.of(
                "<sun.awt.Win32GraphicsDevice: java.awt.DisplayMode getCurrentDisplayMode(int)>",
                "<sun.java2d.d3d.D3DGraphicsDevice: java.awt.DisplayMode getCurrentDisplayModeNative(int)>")) {
            register(sig, m -> {
                NativeBody body = new NativeBody(m);
                body.copy(body.helper.getReturnVar(), body.make(displayMode, null, null, null, null));
                return body.build();
            });
        }
        for (String sig : List.of(
                "<sun.awt.Win32GraphicsDevice: void enumDisplayModes(int,java.util.ArrayList)>",
                "<sun.java2d.d3d.D3DGraphicsDevice: void enumDisplayModesNative(int,java.util.ArrayList)>")) {
            register(sig, m -> {
                NativeBody body = new NativeBody(m);
                body.invoke("<java.util.ArrayList: boolean add(java.lang.Object)>",
                        body.helper.getParam(1), body.make(displayMode, null, null, null, null));
                return body.build();
            });
        }
        for (String sig : List.of(
                "<sun.awt.Win32GraphicsDevice: java.awt.image.ColorModel makeColorModel(int,boolean)>",
                "<sun.awt.windows.WToolkit: java.awt.image.ColorModel makeColorModel()>")) {
            register(sig, m -> {
                NativeBody body = new NativeBody(m);
                Var result = body.helper.getReturnVar();
                // named by native code only
                if (hierarchy.getJREClass("sun.awt.Win32ColorModel24") != null) {
                    // named by native code only
                if (hierarchy.getJREClass("sun.awt.Win32ColorModel24") != null) {
                    // named by native code only
                if (hierarchy.getJREClass("sun.awt.Win32ColorModel24") != null) {
                    body.copy(result, body.make("<sun.awt.Win32ColorModel24: void <init>()>"));
                }
                }
                }
                body.copy(result, body.make(
                        "<java.awt.image.DirectColorModel: void <init>(int,int,int,int)>", null, null, null, null));
                body.copy(result, body.make(
                        "<java.awt.image.IndexColorModel: void <init>(int,int,int[],int,int,java.math.BigInteger)>",
                        null, null, body.array(typeSystem.getArrayType(IntType.INT, 1)), null, null,
                        body.make("<java.math.BigInteger: void <init>(byte[])>",
                                body.array(typeSystem.getArrayType(ByteType.BYTE, 1)))));
                return body.build();
            });
        }
    }

    /**
     * The virtual machine keeps the configuration of each event class, and it
     * knows the event classes that are loaded. What these natives hand over
     * is held by no field of the library: the plugin {@code FlightRecorderModel}
     * of the pointer analysis connects the variables made here.
     */
    private void initFlightRecorderModels() {
        register("<jdk.jfr.internal.JVM: boolean setConfiguration(java.lang.Class,jdk.jfr.internal.event.EventConfiguration)>", m -> {
            NativeBody body = new NativeBody(m);
            body.copy(body.helper.newTempVar(m.getParamType(1)), body.helper.getParam(1));
            return body.build();
        });
        register("<jdk.jfr.internal.JVM: java.lang.Object getConfiguration(java.lang.Class)>", m -> {
            NativeBody body = new NativeBody(m);
            body.copy(body.helper.getReturnVar(), body.helper.newTempVar(m.getReturnType()));
            return body.build();
        });
        register("<jdk.jfr.internal.JVM: java.util.List getAllEventClasses()>", m -> {
            NativeBody body = new NativeBody(m);
            Var classes = body.make("<java.util.ArrayList: void <init>()>");
            body.invoke("<java.util.ArrayList: boolean add(java.lang.Object)>", classes,
                    body.helper.newTempVar(typeSystem.getClassType(ClassNames.CLASS)));
            body.copy(body.helper.getReturnVar(), classes);
            return body.build();
        });
    }

    private static final String MEMORY_USAGE =
            "<java.lang.management.MemoryUsage: void <init>(long,long,long,long)>";

    /**
     * The constructors of the wrappers of primitive values that natives make.
     */
    private static final List<String> WRAPPERS = List.of(
            "<java.lang.Boolean: void <init>(boolean)>",
            "<java.lang.Character: void <init>(char)>",
            "<java.lang.Byte: void <init>(byte)>",
            "<java.lang.Short: void <init>(short)>",
            "<java.lang.Integer: void <init>(int)>",
            "<java.lang.Long: void <init>(long)>",
            "<java.lang.Float: void <init>(float)>",
            "<java.lang.Double: void <init>(double)>");

    // --------------------------------------------------------------------
    // Convenient methods for helping create native model.
    // --------------------------------------------------------------------

    /**
     * Registers models for specific native methods. A method that the library
     * of a version before {@link #CHECKED_VERSION} does not have is ignored,
     * and so is one whose class is absent.
     *
     * @throws IllegalArgumentException if the library of a checked version has
     *                                  the class of the method, but no such
     *                                  native
     */
    private void register(String methodSig, Function<JMethod, IR> model) {
        JMethod method = hierarchy.getJREMethod(methodSig);
        if (method != null
                && (method.isNative() || javaVersion < CHECKED_VERSION)) {
            models.put(method, model);
            return;
        }
        if (javaVersion >= CHECKED_VERSION
                && hierarchy.getJREClass(StringReps.getClassNameOf(methodSig)) != null) {
            throw new IllegalArgumentException(methodSig
                    + " is no native method of the library of Java " + javaVersion);
        }
    }

    /**
     * Registers a model of a native that the library no longer has in
     * {@link #CHECKED_VERSION}.
     */
    private void registerOld(String methodSig, Function<JMethod, IR> model) {
        if (javaVersion < CHECKED_VERSION) {
            register(methodSig, model);
        }
    }

    /**
     * Creates an IR which contains a store statement to the specified static field.
     */
    private IR storeStaticField(
            JMethod method, String fieldSig,
            Function<IRBuildHelper, Var> getFrom) {
        IRBuildHelper helper = new IRBuildHelper(method);
        JField field = libraryField(fieldSig);
        List<Stmt> stmts = new ArrayList<>();
        stmts.add(new StoreField(new StaticFieldAccess(field.getRef()),
                getFrom.apply(helper)));
        stmts.add(helper.newReturn());
        return helper.build(stmts);
    }

    /**
     * Creates an IR which contains a invoke statement to the specific virtual method.
     */
    private IR invokeVirtualMethod(
            JMethod method, String calleeSig,
            Function<IRBuildHelper, Var> getRecv,
            Function<IRBuildHelper, Var> getRet) {
        IRBuildHelper helper = new IRBuildHelper(method);
        JMethod callee = libraryMethod(calleeSig);
        List<Stmt> stmts = new ArrayList<>();
        InvokeVirtual callSite = new InvokeVirtual(
                callee.getRef(), getRecv.apply(helper), List.of());
        stmts.add(new Invoke(method, callSite, getRet.apply(helper)));
        stmts.add(helper.newReturn());
        return helper.build(stmts);
    }

    /**
     * Creates an IR which allocates a new object, invokes its specified
     * constructor, and returns it.
     */
    private IR allocateObject(
            JMethod method, String ctorSig,
            Function<IRBuildHelper, List<Var>> getArgs) {
        IRBuildHelper helper = new IRBuildHelper(method);
        JMethod ctor = libraryMethod(ctorSig);
        ClassType type = ctor.getDeclaringClass().getType();
        Var base = helper.newTempVar(type);
        List<Stmt> stmts = new ArrayList<>();
        stmts.add(new New(method, base, new NewInstance(type)));
        stmts.add(new Invoke(method,
                new InvokeSpecial(ctor.getRef(), base, getArgs.apply(helper))));
        stmts.add(new Copy(helper.getReturnVar(), base));
        stmts.add(helper.newReturn());
        return helper.build(stmts);
    }

    /**
     * Creates an IR which allocates a new array object, fills the array by a
     * new-created (but uninitialized) object as content, and returns the array.
     */
    private IR allocateArray(JMethod method, Type elemType) {
        IRBuildHelper helper = new IRBuildHelper(method);
        List<Stmt> stmts = new ArrayList<>();
        Var len = helper.newTempVar(IntType.INT);
        ArrayType arrayType = typeSystem.getArrayType(elemType, 1);
        Var array = helper.getReturnVar();
        stmts.add(new New(method, array, new NewArray(arrayType, len)));
        if (elemType instanceof ClassType) {
            // if the element type is of class type, then we create an
            // uninitialized object as array content (can be seen as
            // a place holder object).
            Var elem = helper.newTempVar(elemType);
            stmts.add(new New(method, elem,
                    new NewInstance((ClassType) elemType)));
            stmts.add(new StoreArray(new ArrayAccess(array, len), elem));
        }
        stmts.add(helper.newReturn());
        return helper.build(stmts);
    }

    /**
     * Creates an IR which returns a new-created (but uninitialized) object.
     */
    private static IR allocate(JMethod method, ClassType type) {
        IRBuildHelper helper = new IRBuildHelper(method);
        return helper.build(List.of(
                new New(method, helper.getReturnVar(), new NewInstance(type)),
                helper.newReturn()));
    }

    /**
     * Creates an IR which returns a new array, of one or two dimensions, of an
     * object whose fields of the type String are set.
     */
    private IR allocateFilledArray(JMethod method, ClassType elemType, int dimensions) {
        IRBuildHelper helper = new IRBuildHelper(method);
        List<Stmt> stmts = new ArrayList<>();
        Var elem = helper.newTempVar(elemType);
        stmts.add(new New(method, elem, new NewInstance(elemType)));
        storeStrings(method, helper, elem, elemType, stmts);
        Var i = helper.newTempVar(IntType.INT);
        for (int dimension = 1; dimension <= dimensions; dimension++) {
            ArrayType arrayType = typeSystem.getArrayType(elemType, dimension);
            Var array = helper.newTempVar(arrayType);
            stmts.add(new New(method, array, new NewArray(arrayType, i)));
            stmts.add(new StoreArray(new ArrayAccess(array, i), elem));
            elem = array;
        }
        stmts.add(new Copy(helper.getReturnVar(), elem));
        stmts.add(helper.newReturn());
        return helper.build(stmts);
    }

    /**
     * Registers a model that needs other members of the library, which a
     * version of it before {@link #CHECKED_VERSION} may not have.
     */
    private void register(String methodSig, List<String> needed, Function<JMethod, IR> model) {
        if (javaVersion >= CHECKED_VERSION || needed.stream().allMatch(sig -> sig.contains("(")
                ? hierarchy.getJREMethod(sig) != null
                : hierarchy.getJREField(sig) != null)) {
            register(methodSig, model);
        }
    }

    /**
     * Creates an IR which returns a network interface, or an array of one, with
     * its names, addresses, parent and children.
     */
    private IR networkInterface(JMethod method) {
        NativeBody body = new NativeBody(method);
        Var made = body.make("<java.net.NetworkInterface: void <init>()>");
        ClassType type = (ClassType) made.getType();
        storeStrings(method, body.helper, made, type, body.stmts);
        Var addresses = body.array(typeSystem.getArrayType(typeSystem.getClassType("java.net.InetAddress"), 1));
        Var bindings = body.array(typeSystem.getArrayType(typeSystem.getClassType("java.net.InterfaceAddress"), 1));
        Var binding = body.make("<java.net.InterfaceAddress: void <init>()>");
        for (String constructor : ADDRESSES) {
            Var address = body.make(constructor);
            body.store(addresses, address);
            body.set(binding, "<java.net.InterfaceAddress: java.net.InetAddress address>", address);
        }
        body.set(binding, "<java.net.InterfaceAddress: java.net.Inet4Address broadcast>",
                body.make(ADDRESSES.get(0)));
        body.store(bindings, binding);
        Var interfaces = body.array(typeSystem.getArrayType(type, 1));
        body.store(interfaces, made);
        body.set(made, "<java.net.NetworkInterface: java.net.InetAddress[] addrs>", addresses);
        body.set(made, "<java.net.NetworkInterface: java.net.InterfaceAddress[] bindings>", bindings);
        body.set(made, "<java.net.NetworkInterface: java.net.NetworkInterface[] childs>", interfaces);
        body.set(made, "<java.net.NetworkInterface: java.net.NetworkInterface parent>", made);
        body.copy(body.helper.getReturnVar(),
                method.getReturnType() instanceof ArrayType ? interfaces : made);
        return body.build();
    }

    /**
     * The constructors of the addresses that natives make.
     */
    private static final List<String> ADDRESSES = List.of(
            "<java.net.Inet4Address: void <init>()>",
            "<java.net.Inet6Address: void <init>()>");

    /**
     * The statements of a native's model.
     */
    private class NativeBody {

        private final JMethod method;

        private final IRBuildHelper helper;

        private final List<Stmt> stmts = new ArrayList<>();

        private NativeBody(JMethod method) {
            this.method = method;
            this.helper = new IRBuildHelper(method);
        }

        /**
         * Makes an object that no constructor is called on.
         */
        private Var make(ClassType type) {
            Var made = helper.newTempVar(type);
            stmts.add(new New(method, made, new NewInstance(type)));
            return made;
        }

        private Var string() {
            return make(typeSystem.stringType());
        }

        /**
         * Makes an object by a constructor; a null argument is a value that is
         * no object.
         */
        private Var make(String constructor, Var... args) {
            JMethod init = libraryMethod(constructor);
            Var made = make(init.getDeclaringClass().getType());
            stmts.add(new Invoke(method,
                    new InvokeSpecial(init.getRef(), made, arguments(init, args))));
            return made;
        }

        private Var call(String signature, Var... args) {
            JMethod callee = libraryMethod(signature);
            Var result = helper.newTempVar(callee.getReturnType());
            stmts.add(new Invoke(method,
                    new InvokeStatic(callee.getRef(), arguments(callee, args)), result));
            return result;
        }

        private Var invoke(String signature, Var base, Var... args) {
            JMethod callee = libraryMethod(signature);
            MethodRef ref = callee.getRef();
            List<Var> vars = arguments(callee, args);
            Var result = callee.getReturnType() instanceof ReferenceType
                    ? helper.newTempVar(callee.getReturnType()) : null;
            stmts.add(new Invoke(method, callee.isPrivate()
                    ? new InvokeSpecial(ref, base, vars)
                    : new InvokeVirtual(ref, base, vars), result));
            return result;
        }

        private List<Var> arguments(JMethod callee, Var[] args) {
            List<Var> vars = new ArrayList<>();
            for (int i = 0; i < args.length; i++) {
                vars.add(args[i] != null ? args[i] : helper.newTempVar(callee.getParamType(i)));
            }
            return vars;
        }

        private Var array(ArrayType type) {
            Var array = helper.newTempVar(type);
            stmts.add(new New(method, array,
                    new NewArray(type, helper.newTempVar(IntType.INT))));
            return array;
        }

        private void store(Var array, Var elem) {
            stmts.add(new StoreArray(
                    new ArrayAccess(array, helper.newTempVar(IntType.INT)), elem));
        }

        private void set(Var base, String field, Var value) {
            stmts.add(new StoreField(new InstanceFieldAccess(
                    libraryField(field).getRef(), base), value));
        }

        private Var load(String staticField) {
            JField field = libraryField(staticField);
            Var value = helper.newTempVar(field.getType());
            stmts.add(new LoadField(value, new StaticFieldAccess(field.getRef())));
            return value;
        }

        private void copy(Var to, Var from) {
            stmts.add(new Copy(to, from));
        }

        private IR build() {
            stmts.add(helper.newReturn());
            return helper.build(stmts);
        }
    }

    /**
     * Creates an IR which sets the fields of the type String of a parameter,
     * or, if the parameter is an array, of its elements.
     */
    private IR fillParam(JMethod method, int index) {
        IRBuildHelper helper = new IRBuildHelper(method);
        List<Stmt> stmts = new ArrayList<>();
        Var filled = helper.getParam(index);
        Type type = method.getParamType(index);
        if (type instanceof ArrayType arrayType) {
            type = arrayType.elementType();
            Var elem = helper.newTempVar(type);
            stmts.add(new LoadArray(elem, new ArrayAccess(
                    filled, helper.newTempVar(IntType.INT))));
            filled = elem;
        }
        storeStrings(method, helper, filled, (ClassType) type, stmts);
        stmts.add(helper.newReturn());
        return helper.build(stmts);
    }

    /**
     * Adds the statements that store a new string in each instance field of
     * the type String that {@code type} declares.
     */
    private void storeStrings(JMethod method, IRBuildHelper helper,
                              Var base, ClassType type, List<Stmt> stmts) {
        for (JField field : type.getJClass().getDeclaredFields()) {
            if (!field.isStatic() && field.getType().equals(typeSystem.stringType())) {
                Var value = helper.newTempVar(typeSystem.stringType());
                stmts.add(new New(method, value,
                        new NewInstance(typeSystem.stringType())));
                stmts.add(new StoreField(
                        new InstanceFieldAccess(field.getRef(), base), value));
            }
        }
    }

    /**
     * Creates an IR which returns a new array of addresses, one made by each
     * constructor from the first parameter, the host name, and a new array of
     * bytes.
     */
    private IR allocateAddresses(JMethod method, List<String> constructors) {
        IRBuildHelper helper = new IRBuildHelper(method);
        List<Stmt> stmts = new ArrayList<>();
        Var i = helper.newTempVar(IntType.INT);
        stmts.add(new New(method, helper.getReturnVar(),
                new NewArray((ArrayType) method.getReturnType(), i)));
        for (String signature : constructors) {
            JMethod constructor = libraryMethod(signature);
            ClassType type = constructor.getDeclaringClass().getType();
            ArrayType bytesType = (ArrayType) constructor.getParamType(1);
            Var bytes = helper.newTempVar(bytesType);
            Var address = helper.newTempVar(type);
            stmts.add(new New(method, bytes, new NewArray(bytesType, i)));
            stmts.add(new New(method, address, new NewInstance(type)));
            stmts.add(new Invoke(method, new InvokeSpecial(constructor.getRef(),
                    address, List.of(helper.getParam(0), bytes))));
            stmts.add(new StoreArray(
                    new ArrayAccess(helper.getReturnVar(), i), address));
        }
        stmts.add(helper.newReturn());
        return helper.build(stmts);
    }

    /**
     * Creates an IR of {@code void Thread.start[0]()}, which runs the thread
     * as the virtual machine does: it passes what {@code run} throws to
     * {@code dispatchUncaughtException}, drops what that method throws, and
     * calls {@code exit}. Nothing is thrown to the caller.
     */
    private IR startThread(JMethod method) {
        JMethod dispatch = hierarchy.getJREMethod(
                "<java.lang.Thread: void dispatchUncaughtException(java.lang.Throwable)>");
        if (dispatch == null) { // before Java 5
            if (javaVersion >= CHECKED_VERSION) {
                throw missing("<java.lang.Thread: void dispatchUncaughtException(java.lang.Throwable)>");
            }
            return invokeVirtualMethod(method, "<java.lang.Thread: void run()>",
                    IRBuildHelper::getThisVar, b -> null);
        }
        IRBuildHelper helper = new IRBuildHelper(method);
        ClassType throwable = typeSystem.getClassType(ClassNames.THROWABLE);
        Var thisVar = helper.getThisVar();
        Stmt run = new Invoke(method, new InvokeVirtual(
                libraryMethod("<java.lang.Thread: void run()>").getRef(),
                thisVar, List.of()));
        Catch uncaught = new Catch(helper.newTempVar(throwable));
        Stmt dispatchUncaught = new Invoke(method, new InvokeVirtual(
                dispatch.getRef(), thisVar, List.of(uncaught.getExceptionRef())));
        Stmt exit = new Invoke(method, new InvokeVirtual(
                libraryMethod("<java.lang.Thread: void exit()>").getRef(),
                thisVar, List.of()));
        Catch dropped = new Catch(helper.newTempVar(throwable));
        return helper.build(
                List.of(run, uncaught, dispatchUncaught, exit, dropped, helper.newReturn()),
                List.of(new ExceptionEntry(run, uncaught, uncaught, throwable),
                        new ExceptionEntry(dispatchUncaught, dropped, dropped, throwable)));
    }

    private Invoke invokeCurrentThread(JMethod method, Var result) {
        JMethod callee = libraryMethod("<java.lang.Thread: java.lang.Thread currentThread()>");
        return new Invoke(method, new InvokeStatic(callee.getRef(), List.of()), result);
    }

    @Serial
    private void writeObject(ObjectOutputStream s) throws IOException {
        s.defaultWriteObject();
    }

    @Serial
    private void readObject(ObjectInputStream s) throws IOException,
            ClassNotFoundException {
        s.defaultReadObject();
        models = newMap();
        initModels();
    }
}
