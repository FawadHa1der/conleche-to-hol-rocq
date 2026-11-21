(** Insert both source clock reads around a real eligible checker call.
    The task successor is supplied by the actual task step; its checker
    result is retained exactly, including a diagnostic failure. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourcePoolTimedTasks SourcePoolTimedCanonical SourcePoolTimedCounts SourcePoolTimedSchedule
 SourceDiagnosticPoolTasks SourceDiagnosticPoolReferences SourceDiagnosticPoolInterleaving SourceDiagnosticPoolResults ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolTimedCheckExecution.
Module T:=SourcePoolTimedTasks.
Module B:=SourceDiagnosticPoolTasks.
Module Q:=SourceDiagnosticPoolReferences.
Module P:=SourceDiagnosticPoolInterleaving.
Module K:=SourcePoolTimedCanonical.
Module A:=SourcePoolTimedSchedule.
Theorem complete core fe pcs w s next worker k observed started:
 T.phase s=T.Running started->K.Good s->
 nth_error(Q.workers(B.pool(T.tasks s)))w=Some worker->Q.control worker=Q.Plain(P.Read k observed)->
 (k<?observed)=true->B.advance core fe pcs w(T.tasks s)=Some next->
 exists out trace,T.Runs core fe pcs s trace out /\ T.tasks out=next /\ K.Good out /\ T.phase out=T.Running started.
Proof.
 intros Phase Good Worker Control Eligible Step.
 destruct(K.lookup _ _ K.Pair _ _ Good w worker Worker)as[local[Local Pair]].
 assert(Fresh:T.timing local=T.Fresh)by(unfold K.Pair in Pair;rewrite Control in Pair;exact Pair).
 destruct local as[time stats];cbn[T.timing]in Fresh;subst time.
 pose proof Step as Base;unfold B.advance in Base.
 destruct(w<?B.spawned(T.tasks s))eqn:Spawned;[|discriminate].
 unfold Q.tick in Base;rewrite Worker,Control in Base.
 destruct(nth_error pcs k)as[pc|]eqn:Pc;[|discriminate];rewrite Eligible in Base.
 cbn[option_map]in Base;injection Base;intro Next.
 set(value:=SourceDiagnosticPoolResults.worker core fe k pc).
 set(checked:=Q.mkWorker(Q.remaining worker)(Q.Plain(P.Computed k observed value))(Q.claims worker)(Q.rows worker)).
 assert(Workers:Q.workers(B.pool next)=ExportRoundsSet.set Q.Worker(Q.workers(B.pool(T.tasks s)))w checked).
 {rewrite <-Next;reflexivity. }
 set(before:=T.withLocal s w(T.mkWorker(T.Started k 0)stats)).
 set(middle:=T.mkState next(ExportRoundsSet.set T.Worker(T.locals s)w(T.mkWorker(T.Started k 0)stats))(T.phase s)).
 set(after:=T.withLocal middle w(T.mkWorker(T.Measured k 0 0)stats)).
 assert(Before:T.step core fe pcs(T.BeforeCheck w 0)s=Some before).
 {unfold T.step;rewrite Phase;unfold T.beforeClock;rewrite Spawned,Worker,Local,Control;cbn[T.timing];rewrite Eligible;reflexivity. }
 assert(BeforeLocal:nth_error(T.locals before)w=Some(T.mkWorker(T.Started k 0)stats))by(exact(A.set_at _ _ _ _ _ Local)).
 assert(Advance:T.step core fe pcs(T.Advance w)before=Some middle).
 {unfold T.step;change(T.phase before=T.Running started)in Phase.
  rewrite Phase;unfold T.advance;change(nth_error(Q.workers(B.pool(T.tasks s)))w)with(nth_error(Q.workers(B.pool(T.tasks before)))w)in Worker.
  rewrite Worker,BeforeLocal,Control;cbn[T.timing T.allowed];rewrite Eligible,Nat.eqb_refl.
  change(B.advance core fe pcs w(T.tasks before))with(B.advance core fe pcs w(T.tasks s));rewrite Step.
  cbn[option_map T.account];unfold before,T.withLocal;cbn[T.locals T.phase];rewrite A.set_twice;reflexivity. }
 assert(Checked:nth_error(Q.workers(B.pool(T.tasks middle)))w=Some checked).
 {change(nth_error(Q.workers(B.pool next))w=Some checked);rewrite Workers;exact(A.set_at _ _ _ _ _ Worker). }
 assert(MiddleLocal:nth_error(T.locals middle)w=Some(T.mkWorker(T.Started k 0)stats))by(exact(A.set_at _ _ _ _ _ Local)).
 assert(After:T.step core fe pcs(T.AfterCheck w 0)middle=Some after).
 {unfold T.step;change(T.phase middle)with(T.phase s);rewrite Phase;unfold T.afterClock;rewrite Checked,MiddleLocal.
  cbn[checked Q.control T.timing];rewrite Nat.eqb_refl;reflexivity. }
 exists after,(T.events(T.BeforeCheck w 0)++T.events(T.Advance w)++T.events(T.AfterCheck w 0)).
 split.
 - exact(A.trans _ _ _ _ _ _ _ _(A.one _ _ _ _ _ _ Before)
     (A.trans _ _ _ _ _ _ _ _(A.one _ _ _ _ _ _ Advance)(A.one _ _ _ _ _ _ After))).
 - split;[reflexivity|split;[|exact Phase]].
   unfold K.Good,after,T.withLocal,middle;cbn[T.tasks T.locals];rewrite Workers,A.set_twice.
   apply SourcePoolTimedCounts.set_pair;[exact Good|unfold K.Pair;cbn[checked Q.control T.timing K.Time];eauto].
Qed.
End SourcePoolTimedCheckExecution.
Print Assumptions SourcePoolTimedCheckExecution.complete.
