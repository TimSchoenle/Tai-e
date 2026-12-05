package p;

/**
 * Package-private methods, called from their own package.
 */
public class PackageBase {

    void m() {
        MethodSelectionHit.hit("PackageBase.m");
    }

    public static void callPackagePrivate(PackageBase base) {
        base.m();
    }

    public static class Transitive {
        void m() {
            MethodSelectionHit.hit("Transitive.m");
        }
    }

    public static class TransitiveMiddle extends Transitive {
        @Override
        public void m() {
            MethodSelectionHit.hit("TransitiveMiddle.m");
        }
    }

    public static void callTransitive(Transitive receiver) {
        receiver.m();
    }

    public static class SamePackage {
        void m() {
            MethodSelectionHit.hit("SamePackage.m");
        }
    }

    public static void callSamePackage(SamePackage receiver) {
        receiver.m();
    }
}
