import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.PriorityQueue;

/**
 * Fixture of ArraySelfStoresTest with the JDK analysed: collections whose
 * JDK methods store elements of an array back into the same array.
 */
class SelfStoresJdk {

    static Object sink;

    public static void main(String[] args) {
        List<Object> list = new ArrayList<>();
        list.add("a");
        list.add(Integer.valueOf(1));
        list.remove(0);
        PriorityQueue<String> queue = new PriorityQueue<>();
        queue.add("b");
        queue.add("c");
        sink = queue.poll();
        String[] words = {"x", "y"};
        Arrays.sort(words);
        Object[] mixed = {Long.valueOf(2), Long.valueOf(3)};
        Arrays.sort(mixed);
        sink = list.get(0);
        sink = mixed[0];
        sink = words[0];
    }
}
