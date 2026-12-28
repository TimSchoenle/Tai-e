/** A class of the library that is not named as a container. */
public class Shelf {

    private Object kept;

    public void put(Object value) {
        kept = value;
    }

    public Object get() {
        return kept;
    }
}
