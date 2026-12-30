package annotated;

public class OnlyByComponent implements Reads {
    @Override
    public Object read() {
        return "of a component";
    }
}
