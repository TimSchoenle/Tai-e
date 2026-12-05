package q;

import p.MethodSelectionHit;
import p.PackageBase;

/**
 * Subclasses, in another package, of classes with package-private methods.
 */
public class OtherPackage {

    /**
     * Does not override PackageBase.m.
     */
    public static class Sub extends PackageBase {
        void m() {
            MethodSelectionHit.hit("Sub.m");
        }

        public void call() {
            m();
        }
    }

    /**
     * Overrides PackageBase.Transitive.m, as it overrides TransitiveMiddle.m.
     */
    public static class TransitiveSub extends PackageBase.TransitiveMiddle {
        @Override
        public void m() {
            MethodSelectionHit.hit("TransitiveSub.m");
        }
    }

    public static class SamePackageMiddle extends PackageBase.SamePackage {
        public void m() {
            MethodSelectionHit.hit("SamePackageMiddle.m");
        }
    }
}
