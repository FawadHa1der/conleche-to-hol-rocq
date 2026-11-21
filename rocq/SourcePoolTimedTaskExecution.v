(** Every finite real task schedule extends to a finite clocked schedule.
    Eligibility is decided by the real worker control, and both clocks are
    inserted around exactly those checker calls that actually execute. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import SourcePoolTimedTasks SourcePoolTimedCanonical SourcePoolTimedSchedule SourcePoolTimedCheckExecution
 SourceDiagnosticPoolTasks SourceDiagnosticPoolReferences SourceDiagnosticPoolInterleaving ExportRoundsSet.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolTimedTaskExecution.
Module T:=SourcePoolTimedTasks.
Module B:=SourceDiagnosticPoolTasks.
Module Q:=SourceDiagnosticPoolReferences.
Module P:=SourceDiagnosticPoolInterleaving.
Module K:=SourcePoolTimedCanonical.
Module A:=SourcePoolTimedSchedule.
Theorem advance core fe pcs w s next started:T.phase s=T.Running started->K.Good s->
 B.advance core fe pcs w(T.tasks s)=Some next->
 exists out trace,T.Runs core fe pcs s trace out /\ T.tasks out=next /\ K.Good out /\ T.phase out=T.Running started.
Proof.
 intros Phase Good Step.
 assert(Exists:exists worker,nth_error(Q.workers(B.pool(T.tasks s)))w=Some worker).
 {pose proof Step as Run;unfold B.advance in Run;destruct(w<?B.spawned(T.tasks s));[|discriminate].
  unfold Q.tick in Run;destruct(nth_error(Q.workers(B.pool(T.tasks s)))w)as[worker|];[eauto|discriminate]. }
 destruct Exists as[worker Worker].
 destruct(K.checking(Q.control worker))eqn:Checking.
 - assert(Read:exists k observed,Q.control worker=Q.Plain(P.Read k observed) /\ (k<?observed)=true).
   {unfold K.checking in Checking;destruct(Q.control worker)as[p| |k|k observed result]eqn:Control;try discriminate.
    destruct p;try discriminate;eauto. }
   destruct Read as[k[observed[Control Eligible]]].
   exact(SourcePoolTimedCheckExecution.complete _ _ _ _ _ _ _ _ _ _ Phase Good Worker Control Eligible Step).
 - destruct(K.lookup _ _ K.Pair _ _ Good w worker Worker)as[local[Local Pair]].
   assert(Allowed:T.allowed(Q.control worker)(T.timing local)=true)by(exact(K.allowed _ _ Pair Checking)).
   set(out:=T.mkState next(ExportRoundsSet.set T.Worker(T.locals s)w(T.account(Q.control worker)local))(T.phase s)).
   assert(Advance:T.advance core fe pcs w s=Some out)by(unfold T.advance;rewrite Worker,Local,Allowed,Step;reflexivity).
   exists out,(T.events(T.Advance w));split.
   + apply A.one;unfold T.step;rewrite Phase;exact Advance.
   + split;[reflexivity|split;[exact(K.advance _ _ _ _ _ _ Good Advance)|exact Phase]].
Qed.
Theorem step core fe pcs action s next started:T.phase s=T.Running started->K.Good s->
 B.step core fe pcs action(T.tasks s)=Some next->
 exists out trace,T.Runs core fe pcs s trace out /\ T.tasks out=next /\ K.Good out /\ T.phase out=T.Running started.
Proof.
 intros Phase Good Step;destruct action;cbn[B.step]in Step.
 - exists(T.withTasks s next),[];split.
   + exact(A.one _ _ _ T.Spawn _ _(ltac:(unfold T.step;rewrite Phase,Step;reflexivity))).
   + split;[reflexivity|split;[|exact Phase]].
     unfold B.spawn in Step;destruct(B.waiting(T.tasks s));[discriminate|].
     destruct(B.spawned(T.tasks s)<?length(Q.workers(B.pool(T.tasks s))));injection Step;intro Equal;subst next;exact Good.
 - exists(T.withTasks s next),[];split.
   + exact(A.one _ _ _ T.Wait _ _(ltac:(unfold T.step;rewrite Phase,Step;reflexivity))).
   + split;[reflexivity|split;[|exact Phase]].
     unfold B.wait in Step;destruct(B.waiting(T.tasks s));[|discriminate].
     destruct(nth_error(Q.workers(B.pool(T.tasks s)))(B.joined(T.tasks s)))as[worker|];[|discriminate].
     destruct(Q.done worker);[|discriminate];injection Step;intro Equal;subst next;exact Good.
 - exact(advance _ _ _ _ _ _ _ Phase Good Step).
Qed.
Theorem runs core fe pcs base final:B.Runs core fe pcs base final->
 forall s started,T.tasks s=base->T.phase s=T.Running started->K.Good s->
 exists out trace,T.Runs core fe pcs s trace out /\ T.tasks out=final /\ K.Good out /\ T.phase out=T.Running started.
Proof.
 intro Run;induction Run;intros timed started Tasks Phase Good.
 - exists timed,[];split;[constructor|split;[exact Tasks|split;assumption]].
 - rewrite <-Tasks in H.
   destruct(step _ _ _ _ _ _ _ Phase Good H)as[midTimed[first[First[Mid[Canonical PhaseMid]]]]].
   destruct(IHRun midTimed started Mid PhaseMid Canonical)as[finalTimed[last[Last[Final[CanonicalOut PhaseOut]]]]].
   exists finalTimed,(first++last);split;[exact(A.trans _ _ _ _ _ _ _ _ First Last)|split;[exact Final|split;assumption]].
Qed.
End SourcePoolTimedTaskExecution.
Print Assumptions SourcePoolTimedTaskExecution.runs.
