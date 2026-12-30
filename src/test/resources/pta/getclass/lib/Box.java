/** Its private field is read by the reflection of another class alone. */
public class Box {

    private final Class<?> boxed;

    public Box(Object o) {
        boxed = o.getClass();
    }
}
