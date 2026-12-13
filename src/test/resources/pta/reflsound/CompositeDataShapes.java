import java.lang.reflect.Method;

/**
 * Methods with the parameters of CompositeDataInvocationHandler#invoke for the
 * IR shape check of option reflection-composite-data-object-guard: only
 * {@code guarded} has its shape (one getDeclaringClass on parameter 1, then
 * the one Method.invoke on that never-assigned parameter); each other method
 * breaks one part of it. Read by the test, never run.
 */
public class CompositeDataShapes {

    static Method other;

    public Object guarded(Object proxy, Method method, Object[] args) throws Exception {
        if (method.getDeclaringClass() == Object.class) {
            return method.invoke(this, args);
        }
        return null;
    }

    public Object reassigned(Object proxy, Method method, Object[] args) throws Exception {
        if (method.getDeclaringClass() == Object.class) {
            // conditional, so that both definitions reach the call and the
            // front end keeps one variable for the parameter
            if (args == null) {
                method = other;
            }
            return method.invoke(this, args);
        }
        return null;
    }

    public Object checkAfter(Object proxy, Method method, Object[] args) throws Exception {
        Object result = method.invoke(this, args);
        return method.getDeclaringClass() == Object.class ? result : null;
    }

    public Object twoChecks(Object proxy, Method method, Object[] args) throws Exception {
        if (method.getDeclaringClass() == Object.class && method.getDeclaringClass() != null) {
            return method.invoke(this, args);
        }
        return null;
    }

    public Object twoInvokes(Object proxy, Method method, Object[] args) throws Exception {
        if (method.getDeclaringClass() == Object.class) {
            method.invoke(this, args);
            return method.invoke(this, args);
        }
        return null;
    }

    public Object otherReceiver(Object proxy, Method method, Object[] args) throws Exception {
        if (method.getDeclaringClass() == Object.class) {
            return other.invoke(this, args);
        }
        return null;
    }

    public Object noCheck(Object proxy, Method method, Object[] args) throws Exception {
        return method.invoke(this, args);
    }

    public Object twoParams(Method method, Object[] args) throws Exception {
        if (method.getDeclaringClass() == Object.class) {
            return method.invoke(this, args);
        }
        return null;
    }
}
