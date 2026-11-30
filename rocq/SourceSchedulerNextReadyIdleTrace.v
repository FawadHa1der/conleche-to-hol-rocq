(** Literal source control for the actual idle path. Sleeping is a
    suspended wait, not a completed wait or an assumed wakeup. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceSchedulerNextReadyControl SourceSchedulerNextReadyTrace
 SourceSchedulerQueueActorIdleDecision SourceSchedulerQueueActorIdlePathFramed.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerNextReadyIdleTrace.
Module N:=SourceSchedulerNextReadyControl.
Module T:=SourceSchedulerNextReadyTrace.
Module D:=SourceSchedulerQueueActorIdleDecision.
Module I:=SourceSchedulerQueueActorIdlePathFramed.
Definition reads stopped count:=N.ReadStop stopped::match count with None=>[]|Some value=>[N.ReadCount value]end.
Definition events stopped count:=[N.Requested;N.Acquired]++reads stopped count++[if I.sleeping count then N.Waited else N.Unlocked].
Definition endpoint low high count:=N.mkState low high(if I.sleeping count then N.Sleeping else N.Stop).
Theorem read_trace n low high stopped count choice:D.SourcePath n low high stopped count choice->
 T.Runs n(N.mkState low high N.LockedStop)(reads stopped count)choice.
Proof.
 intros[mid[Read Rest]];destruct count as[value|].
 - destruct Rest as[False Count];eapply T.two;[exact Read|exact Count].
 - destruct Rest as[True Equal];subst choice;apply T.one;exact Read.
Qed.
Theorem complete n low high stopped count choice:D.SourcePath n low high stopped count choice->
 T.Runs n(N.mkState low high N.Request)(events stopped count)(endpoint low high count).
Proof.
 intro Source;unfold events; eapply T.append with(mid:=N.mkState low high N.LockedStop).
 - eapply T.two;reflexivity.
 - eapply T.append;[eapply read_trace;exact Source|apply T.one;eapply I.source_exit;exact Source].
Qed.
End SourceSchedulerNextReadyIdleTrace.
Print Assumptions SourceSchedulerNextReadyIdleTrace.complete.
