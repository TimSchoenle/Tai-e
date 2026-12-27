/**
 * Methods whose first instruction is the target of a jump, with a parameter
 * that the loop overwrites.
 */
public class LoopToEntry {

    static class Node {

        Node next;

        void visit() {
        }
    }

    static class Last extends Node {

        @Override
        void visit() {
        }
    }

    public static void main(String[] args) {
        Node first = new Node();
        first.next = new Last();
        doWhile(first);
        switched(first, 3);
        plain(first);
    }

    static void doWhile(Node node) {
        do {
            node.visit();
            node = node.next;
        } while (node != null);
    }

    static void switched(Node node, int kind) {
        while (true) {
            node.visit();
            node = node.next;
            if (node == null) {
                return;
            }
            switch (kind) {
                case 1:
                    return;
                case 5000:
                    kind = 1;
                    break;
                default:
            }
        }
    }

    /**
     * No jump leads to the first instruction.
     */
    static void plain(Node node) {
        Node current = node;
        while (current != null) {
            current.visit();
            current = current.next;
        }
    }
}
