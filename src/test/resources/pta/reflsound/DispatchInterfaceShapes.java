import java.lang.reflect.Method;
import java.util.HashMap;
import java.util.Map;

/**
 * Classes of the shape option reflection-rmi-dispatch-interface-methods
 * looks for (a Method.invoke on what Map.get of an instance Map field of this
 * returns) and of other shapes. Not meant to run.
 */
public class DispatchInterfaceShapes {

    public static void main(String[] args) throws Throwable {
        new ShapeMatch().call("a");
        ShapeForeign foreign = new ShapeForeign();
        foreign.call("a");
        new ShapeForeignWriter().write(foreign);
        new ShapePublicField().call("a");
        new ShapeTwoInvokes().call("a");
        new ShapeLocalMap().call("a");
    }
}

class ShapeMatch {

    final Map<String, Method> methods = new HashMap<>();

    Object call(String name) throws Exception {
        Method m = methods.get(name);
        return m.invoke(this);
    }
}

class ShapeForeign {

    Map<String, Method> methods = new HashMap<>();

    Object call(String name) throws Exception {
        Method m = methods.get(name);
        return m.invoke(this);
    }
}

class ShapeForeignWriter {

    void write(ShapeForeign shape) {
        shape.methods = new HashMap<>();
    }
}

class ShapePublicField {

    public final Map<String, Method> methods = new HashMap<>();

    Object call(String name) throws Exception {
        Method m = methods.get(name);
        return m.invoke(this);
    }
}

class ShapeTwoInvokes {

    final Map<String, Method> methods = new HashMap<>();

    Object call(String name) throws Exception {
        Method m = methods.get(name);
        m.invoke(this);
        return m.invoke(this);
    }
}

class ShapeLocalMap {

    final Map<String, Method> methods = new HashMap<>();

    Object call(String name) throws Exception {
        Map<String, Method> local = new HashMap<>(methods);
        Method m = local.get(name);
        return m.invoke(this);
    }
}
