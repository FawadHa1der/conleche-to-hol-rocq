(** Construct the successful cleanup transition and its complete frame. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePoolMonitoredTasks SourcePoolTimedTasks SourcePoolMonitoredSchedule SourcePoolGateInvariant SourcePoolProgressCounter.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolMonitoredUnlock.
Module M:=SourcePoolMonitoredTasks.
Module T:=SourcePoolTimedTasks.
Module G:=SourcePoolGateInvariant.
Module C:=SourcePoolProgressCounter.
Theorem complete core fe pcs stride t0 s w started:G.Good s->T.phase(M.timed s)=T.Running started->
 nth_error(M.gates s)w=Some(M.Unlock None)->exists out,M.Runs core fe pcs stride t0 s[]out /\
 nth_error(M.gates out)w=Some M.Ready /\ C.phase(M.counter out)=C.Unlocked /\
 M.timed out=M.timed s /\ M.live out=M.live s /\ M.waited out=M.waited s /\
 C.count(M.counter out)=C.count(M.counter s) /\ C.cell(M.counter out)=C.cell(M.counter s) /\
 M.gates out=M.gates(M.setGate s w M.Ready).
Proof.
 intros Good Phase Gate;destruct(G.cleanup s w None Good Gate)as[out[Unlock[Unlocked[Count[Cell Ready]]]]].
 assert(Frames:M.timed out=M.timed s /\ M.live out=M.live s /\ M.waited out=M.waited s /\
   M.gates out=M.gates(M.setGate s w M.Ready)).
 {unfold M.unlock in Unlock;rewrite Gate in Unlock;destruct(C.step(C.Release w)(M.counter s))as[[next event]|];inversion Unlock;repeat split;reflexivity. }
 destruct Frames as[Timed[Live[Waited Gates]]];exists out;split.
 - apply(SourcePoolMonitoredSchedule.one _ _ _ _ _ (M.UnlockWorker w)).
   unfold M.step;rewrite Phase;unfold M.pure;rewrite Unlock;reflexivity.
 - repeat split;assumption.
Qed.
End SourcePoolMonitoredUnlock.
Print Assumptions SourcePoolMonitoredUnlock.complete.
