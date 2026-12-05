/**
 * Runs RelayJna and constructs JNA's DefaultCallbackProxy reflectively;
 * the object reaches no relay, but the relay rule cannot tell what a
 * reflective constructor call writes, so the relay must stop.
 */
public class RelayJnaMade {

    public static void main(String[] args) throws Exception {
        RelayJna.main(args);
        Class.forName("com.sun.jna.CallbackReference$DefaultCallbackProxy")
                .getDeclaredConstructors()[0].newInstance(null, RelayJna.class.getMethod("leak"));
    }
}
