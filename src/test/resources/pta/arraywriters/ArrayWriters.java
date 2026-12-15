/**
 * Fixture of ArrayWriterTableTest (option probe-array-writers): the array of
 * the site LISTED takes A by a store statement (STORE-1) and B and C by
 * System.arraycopy from the array of SRC (COPY); the array of OTHER takes
 * the three objects of x by one store (STORE-BIG); the array of LATE takes
 * G by STORE-LATE. The test plugin ArrayWriterFixturePlugin adds a mock
 * object directly to the elements of the array of the variable listed (and
 * again, held by then, at the phase end).
 */
class ArrayWriters {

    public static void main(String[] args) {
        Object[] listed = new Object[2]; // LISTED
        Object[] other = new Object[3]; // OTHER
        Object[] src = new Object[2]; // SRC
        Object a = new A();
        listed[0] = a; // STORE-1
        src[0] = new B();
        src[1] = new C();
        System.arraycopy(src, 0, listed, 0, 2); // COPY
        Object x = new D();
        if (args.length > 0) {
            x = new E();
        }
        if (args.length > 1) {
            x = new F();
        }
        other[0] = x; // STORE-BIG
        Object g = new G();
        Late.arr = new Object[1]; // LATE
        Object[] late = Late.arr;
        late[0] = g; // STORE-LATE
    }
}

/**
 * The array of LATE reaches the base of STORE-LATE through a static field,
 * after g holds G: the store edge carries G by its initial flow.
 */
class Late {

    static Object[] arr;
}

class G {
}

class A {
}

class B {
}

class C {
}

class D {
}

class E {
}

class F {
}
