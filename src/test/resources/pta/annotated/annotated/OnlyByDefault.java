package annotated;

public class OnlyByDefault implements Reads {
    @Override
    public Object read() {
        return "of a default value";
    }
}
