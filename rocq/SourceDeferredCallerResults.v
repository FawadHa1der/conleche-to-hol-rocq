(** Returned values of completed literal release/defer calls. Release
    keeps its first ready key, enqueues only the tail and finishes the
    notification loop before returning. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceDeferredCallerProgram SourceDeferredCallerTraceShapes.
Import ListNotations SourceDeferredCallerProgram.
Unset Implicit Arguments.
Module SourceDeferredCallerResults.
Theorem released local events result:Runs(release local)events(Return result)->result=hd_error local.
Proof.
 destruct local as[|first[|second rest]];cbn[release];intro Run.
 - destruct(SourceDeferredCallerTraceShapes.returned None events(Return result)Run)as[Events Result];injection Result as Equal;exact Equal.
 - destruct(SourceDeferredCallerTraceShapes.returned(Some first)events(Return result)Run)as[Events Result];injection Result as Equal;exact Equal.
 - exact(proj2(SourceDeferredCallerTraceShapes.enqueue_exact(second::rest)(Some first)(length(second::rest))events result Run)).
Qed.
Theorem deferred key events result:Runs(defer key)events(Return result)->
 result=None /\ events=[Locked;Inserted[key];Added 1;Unlocked;Notified].
Proof.
 intro Run;destruct(SourceDeferredCallerTraceShapes.enqueue_exact[key]None 1 events result Run)as[Events Result].
 split;[exact Result|exact Events].
Qed.
End SourceDeferredCallerResults.
Print Assumptions SourceDeferredCallerResults.released.
Print Assumptions SourceDeferredCallerResults.deferred.
