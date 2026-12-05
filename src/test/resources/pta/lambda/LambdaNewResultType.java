import java.util.function.IntFunction;
import java.util.function.Supplier;

/**
 * The object of a constructor reference reaches only results it fits. Under
 * ci, id merges the two constructor references tables (Table::new, as
 * HashMap::new) and optics (Optic::new), so the analysis calls both through
 * the method reference maker (optics::apply style, the outer functional
 * method returns Optic). At run time the class spun for maker casts what
 * apply returns to Optic, so only the Optic object can be the result of
 * maker.make; the Table one is a fact of the imprecise lambda object. The
 * constructor call of Table is still made. plain.get() is a direct call.
 */
public class LambdaNewResultType {

    public static void main(String[] args) {
        IntFunction<Table> tables = Table::new;
        IntFunction<Optic> optics = Optic::new;
        id(tables);
        @SuppressWarnings("unchecked")
        IntFunction<Optic> both = (IntFunction<Optic>) id(optics);
        OpticMaker maker = both::apply;
        Optic made = maker.make(3);
        use(made);

        Supplier<Table> plain = Table::new;
        Table table = plain.get();
        use(table);
    }

    static Object id(Object o) {
        return o;
    }

    static void use(Object o) {
    }

    interface OpticMaker {

        Optic make(int size);
    }

    static class Optic {

        Optic(int size) {
        }
    }

    static class Table {

        Table() {
        }

        Table(int size) {
        }
    }
}
