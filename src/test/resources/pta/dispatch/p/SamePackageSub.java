package p;

import q.OtherPackage;

/**
 * Overrides PackageBase.SamePackage.m, past a method of another package that does not.
 */
public class SamePackageSub extends OtherPackage.SamePackageMiddle {

    public void m() {
        MethodSelectionHit.hit("SamePackageSub.m");
    }
}
