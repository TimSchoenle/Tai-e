import java.lang.reflect.Method;
import java.util.Set;
import java.util.TreeSet;
import java.util.function.Consumer;

import p.PackageBase;
import q.OtherPackage;

/**
 * Calls whose selected method is not the first one of its name and descriptor
 * above the receiver's class. Every case has its own classes, and each method
 * that may be selected records its name, so the recorded names tell what the
 * JVM selects (test MethodSelectionTest).
 */
public class MethodSelection {

    public static final Set<String> SEEN = new TreeSet<>();

    public static void hit(String name) {
        SEEN.add(name);
    }

    public static void main(String[] args) throws Exception {
        new PrivateSub().call();
        privateLambdaBody();
        privateMethodReference();
        nestmate(new NestSub());
        unboundMethodReference(MethodSelection.Unbound::f, new UnboundSub());
        reflection();
        interfacePrivate(new InterfacePrivateImpl());
        new InterfacePrivateImpl().defaultCall();
        new InterfaceLambdaImpl().viaSuper().run();
        ((PrivateHider) new PrivateHiderImpl()).d();
        ((StaticHider) new StaticHiderImpl()).d();
        ((GeneralDefault) new SpecificDefaultSub()).d();
        ((UnrelatedDefault) new Diamond()).d();
        ((InterfaceWithPrivate) new SkipsPrivateInterface()).noise();
        ((PublicAgain) new SkipsPrivateInterface()).e();
        new SkipsPrivateInterface().e();
        new SuperCaller().call();
        new StaticCaller().call();
        redeclaredObjectMethods();
        Runnable unused = () -> hit("unused lambda");
        OtherPackage.Sub sub = new OtherPackage.Sub();
        PackageBase.callPackagePrivate(sub);
        sub.call();
        PackageBase.callTransitive(new OtherPackage.TransitiveSub());
        PackageBase.callSamePackage(new p.SamePackageSub());
    }

    // private, invokevirtual

    static class PrivateBase {
        void call() {
            f();
        }

        private void f() {
            hit("PrivateBase.f");
        }
    }

    static class PrivateSub extends PrivateBase {
        private void f() {
            hit("PrivateSub.f");
        }
    }

    // private lambda bodies, which javac names alike in both classes

    static void privateLambdaBody() {
        new LambdaSub().viaSuper().run();
    }

    static class LambdaBase {
        Runnable make() {
            return () -> {
                use();
                hit("LambdaBase body");
            };
        }

        void use() {
        }
    }

    static class LambdaSub extends LambdaBase {
        @Override
        Runnable make() {
            return () -> {
                use();
                hit("LambdaSub body");
            };
        }

        Runnable viaSuper() {
            return super.make();
        }
    }

    // bound method reference to a private method

    static void privateMethodReference() {
        new ReferenceSub().make().run();
    }

    static class ReferenceBase {
        Runnable make() {
            return this::f;
        }

        private void f() {
            hit("ReferenceBase.f");
        }
    }

    static class ReferenceSub extends ReferenceBase {
        private void f() {
            hit("ReferenceSub.f");
        }
    }

    // private method of a nestmate

    static void nestmate(NestBase base) {
        base.f();
    }

    static class NestBase {
        private void f() {
            hit("NestBase.f");
        }
    }

    static class NestSub extends NestBase {
        public void f() {
            hit("NestSub.f");
        }
    }

    // unbound method reference to a private method of a nestmate

    static void unboundMethodReference(Consumer<Unbound> consumer, Unbound receiver) {
        consumer.accept(receiver);
    }

    static class Unbound {
        private void f() {
            hit("Unbound.f");
        }
    }

    static class UnboundSub extends Unbound {
        private void f() {
            hit("UnboundSub.f");
        }
    }

    // reflection

    static void reflection() throws Exception {
        Method method = ReflectiveBase.class.getDeclaredMethod("f");
        method.setAccessible(true);
        method.invoke(new ReflectiveSub());
    }

    static class ReflectiveBase {
        private void f() {
            hit("ReflectiveBase.f");
        }
    }

    static class ReflectiveSub extends ReflectiveBase {
        private void f() {
            hit("ReflectiveSub.f");
        }
    }

    // private interface methods, from a nestmate and from a default method

    static void interfacePrivate(InterfacePrivate receiver) {
        receiver.f();
    }

    interface InterfacePrivate {
        private void f() {
            hit("InterfacePrivate.f");
        }

        private void g() {
            hit("InterfacePrivate.g");
        }

        default void defaultCall() {
            g();
        }
    }

    interface InterfacePrivateSub extends InterfacePrivate {
        private void f() {
            hit("InterfacePrivateSub.f");
        }

        private void g() {
            hit("InterfacePrivateSub.g");
        }
    }

    static class InterfacePrivateImpl implements InterfacePrivateSub {
    }

    // private lambda bodies of interfaces

    interface InterfaceLambda {
        default Runnable make() {
            return () -> {
                use();
                hit("InterfaceLambda body");
            };
        }

        default void use() {
        }
    }

    interface InterfaceLambdaSub extends InterfaceLambda {
        @Override
        default Runnable make() {
            return () -> {
                use();
                hit("InterfaceLambdaSub body");
            };
        }

        default Runnable viaSuper() {
            return InterfaceLambda.super.make();
        }
    }

    static class InterfaceLambdaImpl implements InterfaceLambdaSub {
    }

    // private and static methods on the way up override nothing

    interface PrivateHider {
        default void d() {
            hit("PrivateHider.d");
        }
    }

    static class PrivateHiderBase {
        private void d() {
            hit("PrivateHiderBase.d");
        }
    }

    static class PrivateHiderImpl extends PrivateHiderBase implements PrivateHider {
    }

    interface StaticHider {
        default void d() {
            hit("StaticHider.d");
        }
    }

    /**
     * The test makes the method public.
     */
    static class StaticHiderBase {
        private static void d() {
            hit("StaticHiderBase.d");
        }
    }

    static class StaticHiderImpl extends StaticHiderBase implements StaticHider {
    }

    // maximally-specific superinterface methods

    interface GeneralDefault {
        default void d() {
            hit("GeneralDefault.d");
        }
    }

    interface SpecificDefault extends GeneralDefault {
        @Override
        default void d() {
            hit("SpecificDefault.d");
        }
    }

    static class SpecificDefaultBase implements SpecificDefault {
    }

    static class SpecificDefaultSub extends SpecificDefaultBase implements GeneralDefault {
    }

    interface OverriddenDefault {
        default void d() {
            hit("OverriddenDefault.d");
        }
    }

    interface AbstractAgain extends OverriddenDefault {
        @Override
        void d();
    }

    interface UnrelatedDefault {
        default void d() {
            hit("UnrelatedDefault.d");
        }
    }

    /**
     * The test removes the method d, which javac requires.
     */
    static class Diamond implements AbstractAgain, UnrelatedDefault {
        @Override
        public void d() {
            hit("Diamond.d");
        }
    }

    // a private interface method is neither resolved nor selected

    interface InterfaceWithPrivate {
        private void e() {
            hit("InterfaceWithPrivate.e");
        }

        default void noise() {
        }
    }

    interface PublicAgain {
        default void e() {
            hit("PublicAgain.e");
        }
    }

    static class SkipsPrivateInterface implements InterfaceWithPrivate, PublicAgain {
    }

    // functional methods that redeclare protected methods of Object

    static Finalizing finalizing;

    static void redeclaredObjectMethods() {
        Cloning cloning = () -> {
            hit("Cloning body");
            return null;
        };
        cloning.clone();
        CloningSub sub = () -> {
            hit("CloningSub body");
            return null;
        };
        sub.clone();
        CloningSub target = () -> {
            hit("Cloning reference body");
            return null;
        };
        Cloning reference = target::clone;
        reference.clone();
        // kept, so that no collection of the lambda object calls the body
        finalizing = () -> hit("Finalizing body");
        finalizing.finalize();
    }

    interface Cloning {
        Object clone();
    }

    interface CloningSub extends Cloning {
    }

    interface Finalizing {
        void finalize();
    }

    // invokespecial of a method of a farther superclass

    static class SuperTop {
        void m() {
            hit("SuperTop.m");
        }
    }

    static class SuperMiddle extends SuperTop {
        @Override
        void m() {
            hit("SuperMiddle.m");
        }
    }

    /**
     * The test replaces SuperMiddle by SuperTop in the super call of m.
     */
    static class SuperCaller extends SuperMiddle {
        void call() {
            super.m();
        }
    }

    // invokespecial of a private method above a static one

    static class StaticBase {
        void m() {
            hit("StaticBase.m");
        }
    }

    /**
     * The test makes the method private.
     */
    static class StaticTop extends StaticBase {
        @Override
        void m() {
            hit("StaticTop.m");
        }
    }

    /**
     * The test makes the method static.
     */
    static class StaticMiddle extends StaticTop {
        @Override
        void m() {
            hit("StaticMiddle.m");
        }
    }

    /**
     * The test replaces StaticMiddle by StaticTop in the super call of m.
     */
    static class StaticCaller extends StaticMiddle {
        void call() {
            super.m();
        }
    }
}
