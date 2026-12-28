/**
 * A library: its maker is called by the application and by itself.
 */
public class Library {

    public static LibraryBox make() {
        return new LibraryBox();
    }

    public static Object first(Object o) {
        LibraryBox box = make();
        box.content = o;
        return box.content;
    }

    public static Object second(Object o) {
        LibraryBox box = make();
        box.content = o;
        return box.content;
    }
}
