/**
 * The calls of {@link LambdaOwnCallTypes}, made directly, and those of
 * {@link LambdaReceiverTypes}, made through another method reference, in one
 * program.
 */
public class LambdaBothCallTypes {

    public static void main(String[] args) {
        LambdaOwnCallTypes.main(args);
        LambdaReceiverTypes.main(args);
    }
}
