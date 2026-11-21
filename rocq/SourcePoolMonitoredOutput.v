(** A concrete successful heartbeat write/flush/unlock schedule. Ownership
    and the printed count come from the monitored gate invariant. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import SourcePoolMonitoredTasks SourcePoolTimedTasks SourcePoolMonitoredSchedule
 SourcePoolGateInvariant SourcePoolProgressCounter SourceIOEffects SourceProcessEffects.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourcePoolMonitoredOutput.
Module M:=SourcePoolMonitoredTasks.
Module T:=SourcePoolTimedTasks.
Module A:=SourcePoolMonitoredSchedule.
Module G:=SourcePoolGateInvariant.
Module C:=SourcePoolProgressCounter.
Theorem complete core fe pcs stride t0 s w k n line started:
 G.Good s->T.phase(M.timed s)=T.Running started->nth_error(M.gates s)w=Some(M.Put k n line)->
 exists out,M.Runs core fe pcs stride t0 s
 [Response(UnitOp(SourceProcessEffects.WriteStderr line))(inr tt);Response(UnitOp SourceProcessEffects.FlushStderr)(inr tt)]out /\
 nth_error(M.gates out)w=Some M.Ready /\ C.phase(M.counter out)=C.Unlocked /\
 M.timed out=M.timed s /\ M.live out=M.live s /\ M.waited out=M.waited s /\
 C.count(M.counter out)=C.count(M.counter s) /\ C.cell(M.counter out)=C.cell(M.counter s) /\ M.gates out=M.gates(M.setGate s w M.Ready).
Proof.
 intros Good Phase Gate;pose proof(Good w(M.Put k n line)Gate)as Owned;cbn[G.Demand]in Owned.
 set(written:=C.mkState(C.count(M.counter s))(C.cell(M.counter s))(C.Written w n)n).
 set(first:=M.setGate(M.withCounter s written)w(M.Flush k n)).
 assert(First:M.step core fe pcs stride t0(M.PutLine w None)s=
 Some(first,[Response(UnitOp(SourceProcessEffects.WriteStderr line))(inr tt)])).
 {unfold M.step;rewrite Phase;unfold M.put;rewrite Gate;unfold C.step;rewrite Owned,Nat.eqb_refl;reflexivity. }
 assert(AtFirst:nth_error(M.gates first)w=Some(M.Flush k n))by(exact(A.set_at _ _ _ _ Gate)).
 set(second:=M.setGate first w(M.Unlock None)).
 assert(Second:M.step core fe pcs stride t0(M.FlushLine w None)first=
 Some(second,[Response(UnitOp SourceProcessEffects.FlushStderr)(inr tt)])).
 {unfold M.step;change(T.phase(M.timed first))with(T.phase(M.timed s));rewrite Phase;unfold M.flush;rewrite AtFirst;reflexivity. }
 assert(AtSecond:nth_error(M.gates second)w=Some(M.Unlock None))by(exact(A.set_at _ _ _ _ AtFirst)).
 set(released:=C.mkState(C.count(M.counter s))(C.cell(M.counter s))C.Unlocked n).
 set(out:=M.setGate(M.withCounter second released)w M.Ready).
 assert(Last:M.step core fe pcs stride t0(M.UnlockWorker w)second=Some(out,[])).
 {unfold M.step;change(T.phase(M.timed second))with(T.phase(M.timed s));rewrite Phase;unfold M.pure,M.unlock;rewrite AtSecond.
  unfold C.step;change(C.phase(M.counter second))with(C.Written w n);cbn[option_map];rewrite Nat.eqb_refl;reflexivity. }
 exists out;split.
 - exact(A.trans _ _ _ _ _ _ _ _ _ _ (A.one _ _ _ _ _ _ _ _ _ First)
   (A.trans _ _ _ _ _ _ _ _ _ _ (A.one _ _ _ _ _ _ _ _ _ Second)(A.one _ _ _ _ _ _ _ _ _ Last))).
 - split;[exact(A.set_at _ _ _ _ AtSecond)|].
   repeat split;try reflexivity.
   unfold out,second,first;cbn[M.gates M.setGate M.withCounter];rewrite !A.array_twice;reflexivity.
Qed.
End SourcePoolMonitoredOutput.
Print Assumptions SourcePoolMonitoredOutput.complete.
