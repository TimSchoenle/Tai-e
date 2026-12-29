/**
 * Interfaces that declare public methods of Object again, some only above the
 * type that is asked, and a class below them.
 */
class InterfaceMethods {

    @interface Mark {
        String value();
    }

    interface Named {
        String toString();

        boolean equals(Object other);

        static Named none() {
            return null;
        }
    }

    interface Below extends Named {
        int hashCode();

        default void act() {
        }

        static Below own() {
            return null;
        }
    }

    interface Lowest extends Below, Comparable<Lowest> {
    }

    interface Plain {
        void act();
    }

    static abstract class Implements implements Lowest {
    }

    public static void main(String[] args) {
        System.out.println(new Class<?>[] {Mark.class, Named.class, Below.class, Lowest.class,
                Plain.class, Implements.class}.length);
    }
}
