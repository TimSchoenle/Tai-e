import java.lang.annotation.Annotation;
import java.lang.annotation.Retention;
import java.lang.annotation.RetentionPolicy;

/**
 * Class.getAnnotation over sets of receiver and annotation classes that grow
 * on both sides (array loads, relays, helper methods and receivers that
 * give contexts): classes without annotations, with one, with several in an
 * order other than the annotation classes', an annotation class that no
 * class carries, array classes (Object) twice, and an annotation type as a
 * receiver class (its Retention).
 */
class AnnoLookup {

    public static void main(String[] args) {
        Class<?>[] bases = {P1.class, P2.class, P3.class, M1.class, M2.class,
                M3.class, int[].class, AnnoA.class};
        Class[] annos = {AnnoD.class, AnnoB.class, AnnoA.class, AnnoC.class,
                Object.class, Object[].class, Retention.class, AnnoX.class, AnnoY.class};
        Class<?> base = bases[args.length];
        Class anno = annos[args.length];
        Annotation all = base.getAnnotation(anno);
        Annotation r1 = look(M2.class, AnnoB.class);
        Annotation r2 = look(base, AnnoA.class);
        Annotation r3 = look(M1.class, anno);
        Looker l1 = new Looker();
        Looker l2 = new Looker();
        Annotation r4 = l1.find(M3.class, anno);
        Annotation r5 = l2.find(base, AnnoC.class);
        Class<?> late = relay(relay(relay(M3.class)));
        Class lateAnno = relay(relay(AnnoD.class));
        Annotation r6 = late.getAnnotation(lateAnno);
        Annotation r7 = relay(base).getAnnotation(relay(anno));
        use(all, r1, r2, r3, r4, r5, r6, r7);
    }

    static Annotation look(Class<?> c, Class a) {
        return c.getAnnotation(a);
    }

    static Class relay(Class c) {
        return c;
    }

    static void use(Object... os) {
    }
}

class Looker {

    Annotation find(Class<?> c, Class a) {
        return c.getAnnotation(a);
    }
}

class P1 {
}

class P2 {
}

class P3 {
}

@AnnoA
class M1 {
}

@AnnoA
@AnnoB
class M2 {
}

@AnnoC
@AnnoX
@AnnoB
@AnnoD
@AnnoE
class M3 {
}

@Retention(RetentionPolicy.RUNTIME)
@interface AnnoA {
}

@Retention(RetentionPolicy.RUNTIME)
@interface AnnoB {
}

@Retention(RetentionPolicy.RUNTIME)
@interface AnnoC {
}

@Retention(RetentionPolicy.RUNTIME)
@interface AnnoD {
}

@Retention(RetentionPolicy.RUNTIME)
@interface AnnoE {
}

@Retention(RetentionPolicy.RUNTIME)
@interface AnnoX {
}

@Retention(RetentionPolicy.RUNTIME)
@interface AnnoY {
}
