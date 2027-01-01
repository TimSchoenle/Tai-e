import jdk.jfr.Event;
import jdk.jfr.EventType;
import jdk.jfr.FlightRecorder;

/**
 * Events as a program declares them: the type of an event class is asked of
 * the recorder in the start of the class.
 */
class RecorderEvents {

    static class Ping extends Event {
        static final EventType TYPE = EventType.getEventType(Ping.class);
    }

    /** Named only, never registered. */
    static class Pong extends Event {
    }

    public static void main(String[] args) {
        FlightRecorder.register(Ping.class);
        if (Ping.TYPE.isEnabled()) {
            useType(Ping.TYPE);
        }
        named(null);
        for (EventType type : FlightRecorder.getFlightRecorder().getEventTypes()) {
            useListed(type);
        }
    }

    static void named(Pong pong) {
    }

    static void useType(Object type) {
    }

    static void useListed(Object type) {
    }
}
