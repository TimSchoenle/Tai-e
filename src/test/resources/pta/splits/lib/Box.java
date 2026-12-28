public class Box {

    static class Node {
        Object held;

        Object read() {
            return held;
        }
    }

    private Node node;

    public void put(Object value) {
        node = make(value);
    }

    private static Node make(Object value) {
        Node made = new Node();
        made.held = value;
        return made;
    }

    public Object get() {
        return node.read();
    }
}
