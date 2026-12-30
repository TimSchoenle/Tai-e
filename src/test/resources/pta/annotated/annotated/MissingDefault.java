package annotated;

import java.lang.annotation.Retention;
import java.lang.annotation.RetentionPolicy;

/**
 * No element has it: the JVM throws for every annotation of such an element.
 */
@Retention(RetentionPolicy.RUNTIME)
public @interface MissingDefault {
    Class<?> value() default OnlyMissing.class;
}
