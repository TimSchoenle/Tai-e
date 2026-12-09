import java.util.Arrays;
import java.util.Comparator;

/**
 * Sorts four arrays, each holding objects of its own class, with the JDK's
 * sort routines: ComparableTimSort (Arrays.sort of a1 and a2), TimSort
 * (Arrays.sort of a3 with a comparator) and Arrays.parallelSort of a4. With
 * option premise-sort-own-elements each array keeps only its own elements;
 * the comparisons inside the routines still see every element.
 */
public class SortOwn {

    static class A implements Comparable<Object> {
        public int compareTo(Object o) {
            return 0;
        }
    }

    static class B implements Comparable<Object> {
        public int compareTo(Object o) {
            return 0;
        }
    }

    static class C {
    }

    static class D implements Comparable<Object> {
        public int compareTo(Object o) {
            return 0;
        }
    }

    static class Cmp implements Comparator<Object> {
        public int compare(Object x, Object y) {
            return 0;
        }
    }

    public static void main(String[] args) {
        Object[] a1 = {new A(), new A()};
        Object[] a2 = {new B(), new B()};
        Object[] a3 = {new C(), new C()};
        D[] a4 = {new D(), new D()};
        Arrays.sort(a1);
        Arrays.sort(a2);
        Arrays.sort(a3, new Cmp());
        Arrays.parallelSort(a4);
        use1(a1[0]);
        use2(a2[0]);
        use3(a3[0]);
        use4(a4[0]);
    }

    static void use1(Object o) {
    }

    static void use2(Object o) {
    }

    static void use3(Object o) {
    }

    static void use4(Object o) {
    }
}
