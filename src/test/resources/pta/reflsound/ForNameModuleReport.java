/**
 * Class.forName(Module, String) sites with two, nine and ten targets, for
 * the lines logged while the targets are found.
 */
public class ForNameModuleReport {

    public static void main(String[] args) {
        two(args.length);
        nine(args.length);
        ten(args.length);
    }

    static void two(int i) {
        String name = "Fr0";
        if (i == 1) {
            name = "Fr1";
        }
        Class<?> c = Class.forName(ForNameModuleReport.class.getModule(), name);
        PTAAssert.sizeEquals(2, c);
    }

    static void nine(int i) {
        String name = "Fr0";
        if (i == 1) {
            name = "Fr1";
        }
        if (i == 2) {
            name = "Fr2";
        }
        if (i == 3) {
            name = "Fr3";
        }
        if (i == 4) {
            name = "Fr4";
        }
        if (i == 5) {
            name = "Fr5";
        }
        if (i == 6) {
            name = "Fr6";
        }
        if (i == 7) {
            name = "Fr7";
        }
        if (i == 8) {
            name = "Fr8";
        }
        Class<?> c = Class.forName(ForNameModuleReport.class.getModule(), name);
        PTAAssert.sizeEquals(9, c);
    }

    static void ten(int i) {
        String name = "Fr0";
        if (i == 1) {
            name = "Fr1";
        }
        if (i == 2) {
            name = "Fr2";
        }
        if (i == 3) {
            name = "Fr3";
        }
        if (i == 4) {
            name = "Fr4";
        }
        if (i == 5) {
            name = "Fr5";
        }
        if (i == 6) {
            name = "Fr6";
        }
        if (i == 7) {
            name = "Fr7";
        }
        if (i == 8) {
            name = "Fr8";
        }
        if (i == 9) {
            name = "Fr9";
        }
        Class<?> c = Class.forName(ForNameModuleReport.class.getModule(), name);
        PTAAssert.sizeEquals(10, c);
    }
}

class Fr0 {
}

class Fr1 {
}

class Fr2 {
}

class Fr3 {
}

class Fr4 {
}

class Fr5 {
}

class Fr6 {
}

class Fr7 {
}

class Fr8 {
}

class Fr9 {
}
