/**
 * Loads NamedOnly and ByLoader by constant names only (no other reference to
 * them); names NotLoaded in a method that loads nothing, and a class that
 * does not exist.
 */
public class ForNameMain {

    public static void main(String[] args) throws Exception {
        Object made = Class.forName("NamedOnly").getDeclaredConstructor().newInstance();
        ForNameMain.class.getClassLoader().loadClass("ByLoader");
        try {
            Class.forName("no.such.Missing");
        } catch (ClassNotFoundException ignored) {
            // absent on purpose
        }
        text();
    }

    static String text() {
        return "NotLoaded";
    }
}
