import jdk.efj.EfjOpener;

import java.awt.Cursor;
import java.io.StringWriter;
import java.io.Writer;
import java.lang.reflect.AccessibleObject;
import java.lang.reflect.Field;
import java.lang.reflect.Method;
import java.util.ArrayList;
import java.util.Vector;
import java.util.concurrent.CopyOnWriteArrayList;

/**
 * Option reflection-encapsulated-fields-jdk-rules: which Field.set calls of
 * encapsulated java. fields happen, by AccessibleObject.checkCanSetAccessible
 * (JDK 25). Each store's value is allocated in the method named after its
 * case, and each Field.set runs in EfjSetter (no language access).
 */
public class EncapsulatedFieldJdkRules {

    public static void main(String[] args) throws Exception {
        EfjCursor.subclassOpensProtectedStatic();
        EfjCursor.subclassSetsProtectedStatic();
        EfjWriter.subclassOpensProtectedInstance(new StringWriter());
        EfjGson.readIntoField(new CopyOnWriteArrayList<>());
        jdkOpens(new ArrayList<>());
        EfjReflective.reflectiveOpen(new Vector<>());
    }

    /** A class of the JDK makes the field accessible: the store happens. */
    static void jdkOpens(ArrayList<Object> list) throws Exception {
        Field data = ArrayList.class.getDeclaredField("elementData");
        EfjOpener.open(data);
        EfjSetter.set(data, list, new Object[]{new EfjJdkOpens()});
    }
}

/** A subclass of a public java. class with a protected static field. */
class EfjCursor extends Cursor {

    EfjCursor() {
        super(0);
    }

    /**
     * The subclass may make the protected static field accessible
     * (checkCanSetAccessible), and another class sets it: the store happens.
     */
    static void subclassOpensProtectedStatic() throws Exception {
        Field predefined = Cursor.class.getDeclaredField("predefined");
        predefined.setAccessible(true);
        EfjSetter.setStatic(predefined, new Cursor[]{new EfjCursor()});
    }

    /** The subclass has language access to the field: the store happens. */
    static void subclassSetsProtectedStatic() throws Exception {
        Field predefined = Cursor.class.getDeclaredField("predefined");
        predefined.set(null, new Cursor[2]);
    }
}

/** A subclass of a public java. class with a protected instance field. */
class EfjWriter extends Writer {

    /**
     * setAccessible of a protected instance field outside its module throws
     * (only protected static fields open to a subclass): no store.
     */
    static void subclassOpensProtectedInstance(Writer writer) throws Exception {
        Field lock = Writer.class.getDeclaredField("lock");
        lock.setAccessible(true);
        EfjSetter.set(lock, writer, new EfjProtectedInstance());
    }

    @Override
    public void write(char[] buf, int off, int len) {
    }

    @Override
    public void flush() {
    }

    @Override
    public void close() {
    }
}

/** gson's BoundField#readIntoField of a private java. field: no store. */
class EfjGson {

    static void readIntoField(CopyOnWriteArrayList<Object> list) throws Exception {
        Field array = CopyOnWriteArrayList.class.getDeclaredField("array");
        array.setAccessible(true);
        EfjSetter.set(array, list, new Object[]{new EfjGsonValue()});
    }
}

/**
 * A reflective call of setAccessible outside the JDK opens at most what its
 * caller may (here nothing): no store.
 */
class EfjReflective {

    static void reflectiveOpen(Vector<Object> vector) throws Exception {
        Field data = Vector.class.getDeclaredField("elementData");
        Method setAccessible = AccessibleObject.class.getMethod("setAccessible", boolean.class);
        setAccessible.invoke(data, true);
        EfjSetter.set(data, vector, new Object[]{new EfjReflectiveValue()});
    }
}

class EfjSetter {

    static void set(Field field, Object base, Object value) throws Exception {
        field.set(base, value);
    }

    static void setStatic(Field field, Object value) throws Exception {
        field.set(null, value);
    }
}

class EfjJdkOpens {
}

class EfjProtectedInstance {
}

class EfjGsonValue {
}

class EfjReflectiveValue {
}
