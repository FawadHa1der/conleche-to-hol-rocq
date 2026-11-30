(** The literal five-event installTimed trace contains the actual body
    from its initial shared state to its final shared state, with exactly
    the returned packet and continuation. Clock/live wrappers do not
    substitute another installer result. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceParallelInstallTiming SourceStats.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelInstallTimingBody.
Section Body.
Context(X A:Type)(body:nat->nat->X->X->A->option nat->Prop).
Theorem executed who key before after packet next timing liveBefore liveAfter ts te:
 SourceParallelInstallTiming.Runs X A body who key
 (SourceParallelInstallTiming.mkState X A before liveBefore timing(SourceParallelInstallTiming.Start A))
 [SourceParallelInstallTiming.ClockRead ts;SourceParallelInstallTiming.LiveBegin;SourceParallelInstallTiming.InstallBody;SourceParallelInstallTiming.ClockRead te;SourceParallelInstallTiming.LiveIdle]
 (SourceParallelInstallTiming.mkState X A after liveAfter(SourceStats.add timing key ts te)(SourceParallelInstallTiming.Done A packet next))->
 body who key before after packet next.
Proof.
 intro Run.
 repeat match goal with
 |H:SourceParallelInstallTiming.Runs _ _ _ _ _ _ _ _|-_=>inversion H;subst;clear H
 |H:SourceParallelInstallTiming.Step _ _ _ _ _ _ _ _|-_=>inversion H;subst;clear H
 end;
 cbn[SourceParallelInstallTiming.phase SourceParallelInstallTiming.shared SourceParallelInstallTiming.stats SourceParallelInstallTiming.live]in *;
 try discriminate;try congruence;assumption.
Qed.
End Body.
End SourceParallelInstallTimingBody.
Print Assumptions SourceParallelInstallTimingBody.executed.
