import java.lang.reflect.Method;

/**
 * The jopt relay where no method of the relay arrives: the converter is made
 * for a class without valueOf, and only the other Method object of the
 * reflective call reaches the relay's Method.invoke.
 */
public class RelayJoptBare {

    public static void main(String[] args) throws Exception {
        joptsimple.internal.ValueConverter converter = joptsimple.internal.Reflection.findConverter(RelayJoptBare.class);
        if (converter != null) {
            converter.convert("1");
        }
        Method relay = joptsimple.internal.Reflection.class.getMethod("invoke", Method.class, Object[].class);
        relay.invoke(null, new Object[]{RelayJopt.class.getMethod("leak"), new Object[0]});
    }
}
