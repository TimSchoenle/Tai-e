import java.lang.reflect.Constructor;
import java.util.HashMap;
import java.util.Map;

/**
 * The shape of Gson's ReflectiveTypeAdapterFactory$RecordAdapter: the
 * argument array of the record's canonical constructor is a clone of a
 * defaults array; the read value is stored into the clone, which is passed
 * to Constructor.newInstance. A real run gives the record the HashMap.
 */
public class RecordAcc {

    record R(Map<String, String> m) {
    }

    abstract static class Adapter<A> {
        abstract A createAccumulator();

        abstract void readField(A acc, Object value);

        abstract Object finish(A acc);

        Object read(Object value) {
            A acc = createAccumulator();
            readField(acc, value);
            return finish(acc);
        }
    }

    static final class RecordAdapter extends Adapter<Object[]> {
        private final Constructor<?> constructor;
        private final Object[] defaults;

        RecordAdapter(Constructor<?> constructor) {
            this.constructor = constructor;
            this.defaults = new Object[constructor.getParameterTypes().length];
        }

        @Override
        Object[] createAccumulator() {
            return defaults.clone();
        }

        @Override
        void readField(Object[] acc, Object value) {
            store(acc, 0, value);
        }

        static void store(Object[] target, int index, Object value) {
            target[index] = value;
        }

        @Override
        Object finish(Object[] acc) {
            try {
                return constructor.newInstance(acc);
            } catch (ReflectiveOperationException e) {
                throw new RuntimeException(e);
            }
        }
    }

    public static void main(String[] args) throws Exception {
        Constructor<?> c = R.class.getDeclaredConstructor(Map.class);
        R r = (R) new RecordAdapter(c).read(new HashMap<String, String>());
        use(r.m());
    }

    static void use(Object o) {
    }
}
