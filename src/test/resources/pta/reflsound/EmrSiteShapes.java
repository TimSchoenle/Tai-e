import java.io.Externalizable;
import java.io.ObjectInput;
import java.io.ObjectInputStream;
import java.io.ObjectOutput;
import java.io.ObjectOutputStream;
import java.io.ObjectStreamField;
import java.io.Serializable;
import java.lang.annotation.Retention;
import java.lang.annotation.RetentionPolicy;
import java.lang.reflect.Method;
import java.util.ArrayList;
import java.util.Collections;

/**
 * Fixture of OpenerSiteMembersWideTest (s120 fx67): reflective calls of
 * private JDK members a fed site may open (the private no-arg constructors
 * of Collections and java.time.Ser, ArrayList.writeObject, Collections.swap),
 * and members of each shape of option reflection-openers-site-members-wide.
 */
public class EmrSiteShapes {

    public static void main(String[] args) throws Exception {
        Collections.class.getDeclaredConstructor().newInstance();
        Class.forName("java.time.Ser").getDeclaredConstructor().newInstance();
        Method writeObject = ArrayList.class.getDeclaredMethod("writeObject", ObjectOutputStream.class);
        writeObject.invoke(new ArrayList<>(), (Object) null);
        Method swap = Collections.class.getDeclaredMethod("swap", Object[].class, int.class, int.class);
        swap.invoke(null, new Object[]{new Object[2], 0, 1});
        EssAnno anno = EssUse.class.getAnnotation(EssAnno.class);
        anno.value();
        anno.other();
        new EssRec(1).a();
        EssEnum.values();
        new EssPlain().values();
        new EssPlain().value();
        new EssSer().use();
        new EssNotSer().use();
        new EssExt().toString();
        EssSerLoose.readObject(null);
        EssSerLoose.readObjectNoData();
    }
}

@Retention(RetentionPolicy.RUNTIME)
@interface EssAnno {
    String value();

    int other();
}

@EssAnno(value = "v", other = 1)
class EssUse {
}

record EssRec(int a) {
}

enum EssEnum {
    A
}

interface EssValueIface {
    String value();
}

interface EssValues {
    Object values();
}

class EssPlain implements EssValues, EssValueIface {

    public Object values() {
        return null;
    }

    public String value() {
        return "";
    }
}

class EssSer implements Serializable {

    private static final long serialVersionUID = 1L;

    private static final ObjectStreamField[] serialPersistentFields = {};

    static boolean jfrTracing;

    private void writeObject(ObjectOutputStream out) {
    }

    private void readObject(ObjectInputStream in) {
    }

    private void readObjectNoData() {
    }

    void writeObject(int i) {
    }

    Object writeReplace() {
        return this;
    }

    private static Object readResolve() {
        return null;
    }

    void use() throws Exception {
        writeObject(null);
        readObject(null);
        readObjectNoData();
        writeObject(1);
        writeReplace();
        readResolve();
    }
}

class EssNotSer {

    static final long serialVersionUID = 1L;

    static ObjectStreamField[] serialPersistentFields = {};

    private void writeObject(ObjectOutputStream out) {
    }

    String readResolve() {
        return "";
    }

    void use() {
        writeObject(null);
        readResolve();
    }
}

class EssExt implements Externalizable {

    public EssExt() {
    }

    EssExt(int i) {
    }

    public void writeExternal(ObjectOutput out) {
    }

    public void readExternal(ObjectInput in) {
    }
}

class EssSerLoose implements Serializable {

    protected static long serialVersionUID = 1L;

    public static int readObject(ObjectInputStream in) {
        return 0;
    }

    static void readObjectNoData() {
    }
}

abstract class EssAbsReplace implements Serializable {

    abstract Object writeReplace();

    private Object readResolve() {
        return writeReplace();
    }
}
