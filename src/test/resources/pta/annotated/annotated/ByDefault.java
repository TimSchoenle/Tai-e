package annotated;

import java.lang.annotation.Retention;
import java.lang.annotation.RetentionPolicy;

/**
 * Only its default value names {@link OnlyByDefault}.
 */
@Retention(RetentionPolicy.RUNTIME)
public @interface ByDefault {
    Class<? extends Reads> value() default OnlyByDefault.class;

    Class<?>[] array() default {OnlyInArray.class};
}
