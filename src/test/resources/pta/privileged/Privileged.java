import java.io.IOException;
import java.security.AccessController;
import java.security.PrivilegedAction;
import java.security.PrivilegedActionException;
import java.security.PrivilegedExceptionAction;

/**
 * Actions run by AccessController.doPrivileged, each at a call of its own, with
 * a handler and a result around each. In the JVM a checked exception of a
 * PrivilegedExceptionAction arrives in a PrivilegedActionException, every other
 * one as it is.
 */
@SuppressWarnings("removal")
public class Privileged {

    static class Unchecked extends RuntimeException {
    }

    static class UncheckedOfException extends RuntimeException {
    }

    static class Fatal extends Error {
    }

    static class Checked extends IOException {
    }

    static class CheckedToo extends IOException {
    }

    static class CheckedInside extends IOException {
    }

    /** Neither an Exception nor an Error. */
    static class Bare extends Throwable {
    }

    static class First {
    }

    static class Second {
    }

    static class Third {
    }

    static class Fourth {
    }

    static class Inner {
    }

    static class Outer {
    }

    static class Throws implements PrivilegedAction<Object> {
        @Override
        public Object run() {
            throw new Unchecked();
        }
    }

    static class ThrowsError implements PrivilegedAction<Object> {
        @Override
        public Object run() {
            throw new Fatal();
        }
    }

    static class ThrowsChecked implements PrivilegedExceptionAction<Object> {
        @Override
        public Object run() throws Checked {
            throw new Checked();
        }
    }

    static class ThrowsCheckedToo implements PrivilegedExceptionAction<Object> {
        @Override
        public Object run() throws CheckedToo {
            throw new CheckedToo();
        }
    }

    static class ThrowsUnchecked implements PrivilegedExceptionAction<Object> {
        @Override
        public Object run() {
            throw new UncheckedOfException();
        }
    }

    static class ThrowsBare implements PrivilegedExceptionAction<Object> {
        @Override
        public Object run() {
            Privileged.<RuntimeException>sneak(new Bare());
            return null;
        }
    }

    @SuppressWarnings("unchecked")
    static <T extends Throwable> void sneak(Throwable e) throws T {
        throw (T) e;
    }

    /** Has a part, which an action makes. */
    static class Owner {
        final Part part;

        Owner(Object given) {
            part = AccessController.doPrivileged(new MakesPart());
            part.value = given;
        }
    }

    static class Part {
        Object value;
    }

    static class MakesPart implements PrivilegedAction<Part> {
        @Override
        public Part run() {
            return new Part();
        }
    }

    static class GivesFirst implements PrivilegedAction<Object> {
        @Override
        public Object run() {
            return new First();
        }
    }

    static class GivesSecond implements PrivilegedAction<Object> {
        @Override
        public Object run() {
            return new Second();
        }
    }

    static class GivesInner implements PrivilegedAction<Object> {
        @Override
        public Object run() {
            return new Inner();
        }
    }

    static class GivesOrThrows implements PrivilegedExceptionAction<Object> {
        final Object given;

        GivesOrThrows(Object given) {
            this.given = given;
        }

        @Override
        public Object run() throws Exception {
            Object result = given;
            return result;
        }
    }

    /** An action that runs another one. */
    static class Nests implements PrivilegedAction<Object> {
        @Override
        public Object run() {
            innerResult(AccessController.doPrivileged(new GivesInner()));
            return new Outer();
        }
    }

    /** An action that runs one that fails, and lets its wrapper out. */
    static class NestsChecked implements PrivilegedExceptionAction<Object> {
        @Override
        public Object run() throws PrivilegedActionException {
            return AccessController.doPrivileged(new ThrowsCheckedInside());
        }
    }

    static class ThrowsCheckedInside implements PrivilegedExceptionAction<Object> {
        @Override
        public Object run() throws CheckedInside {
            throw new CheckedInside();
        }
    }

    /** An action that runs itself again. */
    static class Repeats implements PrivilegedAction<Object> {
        int left = 3;

        @Override
        public Object run() {
            return --left == 0 ? new Outer() : AccessController.doPrivileged(this);
        }
    }

    public static void main(String[] args) {
        unchecked();
        error();
        checked();
        checkedToo();
        uncheckedOfExceptionAction();
        nestedChecked();
        firstResult(AccessController.doPrivileged(new GivesFirst()));
        secondResult(AccessController.doPrivileged(new GivesSecond(), null));
        try {
            thirdResult(AccessController.doPrivileged(new GivesOrThrows(new Third())));
        } catch (PrivilegedActionException e) {
            // none
        }
        Fourth fourth = new Fourth();
        fourthResult(AccessController.doPrivileged((PrivilegedAction<Object>) () -> fourth));
        outerResult(AccessController.doPrivileged(new Nests()));
        repeatedResult(AccessController.doPrivileged(new Repeats()));
        bareThrowable();
        Owner one = new Owner(new First());
        Owner two = new Owner(new Second());
        partOfOne(one.part.value);
        partOfTwo(two.part.value);
    }

    static void bareThrowable() {
        try {
            AccessController.doPrivileged(new ThrowsBare());
        } catch (Throwable e) {
            caught(e);
        }
    }

    static void partOfOne(Object o) {
    }

    static void partOfTwo(Object o) {
    }

    static void unchecked() {
        try {
            AccessController.doPrivileged(new Throws());
        } catch (Throwable e) {
            caught(e);
        }
    }

    static void error() {
        try {
            AccessController.doPrivileged(new ThrowsError());
        } catch (Throwable e) {
            caught(e);
        }
    }

    static void checked() {
        try {
            AccessController.doPrivileged(new ThrowsChecked());
        } catch (Throwable e) {
            caught(e);
        }
    }

    static void checkedToo() {
        try {
            AccessController.doPrivileged(new ThrowsCheckedToo(), null);
        } catch (Throwable e) {
            caught(e);
        }
    }

    static void uncheckedOfExceptionAction() {
        try {
            AccessController.doPrivileged(new ThrowsUnchecked());
        } catch (Throwable e) {
            caught(e);
        }
    }

    static void nestedChecked() {
        try {
            AccessController.doPrivileged(new NestsChecked());
        } catch (Throwable e) {
            caught(e);
        }
    }

    static void caught(Throwable e) {
    }

    static void firstResult(Object o) {
    }

    static void secondResult(Object o) {
    }

    static void thirdResult(Object o) {
    }

    static void fourthResult(Object o) {
    }

    static void innerResult(Object o) {
    }

    static void outerResult(Object o) {
    }

    static void repeatedResult(Object o) {
    }
}
