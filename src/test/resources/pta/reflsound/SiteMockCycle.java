import java.lang.reflect.Method;

/**
 * Option reflection-site-mocks with pfg-cycle-collapse: a member array and
 * its member placeholders flow around cycles of plain copies through static
 * fields, so that groups form that hold them.
 */
public class SiteMockCycle {

    static Object arrays0, arrays1, arrays2;

    static Object members0, members1, members2;

    public static void main(String[] args) throws Exception {
        for (int i = 0; i < 3; ++i) {
            arrays0 = arrays1;
            arrays1 = arrays2;
            arrays2 = arrays0;
            arrays0 = SmcTarget.class.getDeclaredMethods();
            Method[] methods = (Method[]) arrays2;
            members0 = members1;
            members1 = members2;
            members2 = members0;
            members0 = methods[0];
            ((Method) members2).invoke(new SmcTarget());
        }
    }
}

class SmcTarget {
    public void target() {
    }
}
