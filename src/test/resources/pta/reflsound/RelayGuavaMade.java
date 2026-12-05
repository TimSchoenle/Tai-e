/**
 * Runs RelayGuava and constructs Guava's TypeVariableInvocationHandler reflectively;
 * the object reaches no relay, but the relay rule cannot tell what a
 * reflective constructor call writes, so the relay must stop.
 */
public class RelayGuavaMade {

    public static void main(String[] args) throws Throwable {
        RelayGuava.main(args);
        Class.forName("com.google.common.reflect.Types$TypeVariableInvocationHandler")
                .getDeclaredConstructors()[0].newInstance(new Object[]{null});
    }
}
