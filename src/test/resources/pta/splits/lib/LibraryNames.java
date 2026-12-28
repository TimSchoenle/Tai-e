/** A library that asks for its caller, which is the library itself. */
public class LibraryNames {

    public static void define() {
        libraryCallerClass().getName();
    }

    static Class<?> libraryCallerClass() {
        try {
            return Class.forName(Thread.currentThread().getStackTrace()[2].getClassName());
        } catch (ClassNotFoundException e) {
            return null;
        }
    }
}
