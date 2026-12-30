package annotated;

public class OnlyInArray implements Reads {
    @Override
    public Object read() {
        return "of an array";
    }
}
