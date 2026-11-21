(** Extend a finite actual timed task schedule with all progress effects.
    Each macro completes before the next timed task action, while the
    existing transition semantics also permits arbitrary interleavings. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourcePoolMonitoredTasks SourcePoolTimedTasks SourcePoolMonitoredReady SourcePoolMonitoredSchedule
 SourcePoolMonitoredBegin SourcePoolMonitoredAdvanceExecution SourcePoolMonitoredSimpleSteps SourcePoolTimedCounts
 SourcePoolTimedInvariant SourcePoolTimedProjection SourceDiagnosticPoolTasks SourceDiagnosticPoolTaskSpawn.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePoolMonitoredTimedExecution.
Module M:=SourcePoolMonitoredTasks.
Module T:=SourcePoolTimedTasks.
Module B:=SourceDiagnosticPoolTasks.
Module R:=SourcePoolMonitoredReady.
Module A:=SourcePoolMonitoredSchedule.
Module C:=SourcePoolTimedCounts.
Module S:=SourcePoolMonitoredSimpleSteps.
Theorem step core fe pcs stride t0 count action s next:R.Good s->C.Balanced(M.timed s)->
 B.Runs core fe pcs(B.initial count(length pcs))(T.tasks(M.timed s))->
 T.step core fe pcs action(M.timed s)=Some next->
 exists out events,M.Runs core fe pcs stride t0 s events out /\ M.timed out=next /\ R.Good out.
Proof.
 intros Good Balanced History Step;pose proof Step as Guard;unfold T.step in Guard.
 destruct(T.phase(M.timed s))as[|started|started ended]eqn:Phase;destruct action;try discriminate.
 - exact(S.start _ _ _ _ _ _ _ _ Good Phase Step).
 - exact(S.spawn _ _ _ _ _ _ _ _ Good Phase Step).
 - exact(S.wait _ _ _ _ _ _ _ _ Good Balanced Phase Step).
 - exact(SourcePoolMonitoredAdvanceExecution.complete _ _ _ _ _ _ _ _ _ _ Good History Phase Step).
 - exact(SourcePoolMonitoredBegin.complete _ _ _ _ _ _ _ _ _ _ Good Phase Step).
 - exact(S.after _ _ _ _ _ _ _ _ _ _ Good Phase Step).
 - exact(S.finish _ _ _ _ _ _ _ _ _ Good Phase Step).
Qed.
Theorem runs core fe pcs stride t0 count timed trace final:T.Runs core fe pcs timed trace final->
 forall s,M.timed s=timed->R.Good s->C.Balanced timed->
 B.Runs core fe pcs(B.initial count(length pcs))(T.tasks timed)->
 exists out events,M.Runs core fe pcs stride t0 s events out /\ M.timed out=final /\ R.Good out.
Proof.
 intro Run;induction Run;intros state Timed Good Balanced History.
 - exists state,[];split;[constructor|split;assumption].
 - assert(Step:T.step core fe pcs action(M.timed state)=Some mid)by(rewrite Timed;exact H).
   destruct(step core fe pcs stride t0 count action state mid Good
     (ltac:(rewrite Timed;exact Balanced))(ltac:(rewrite Timed;exact History))Step)
   as[middle[first[First[Mid GoodMid]]]].
   assert(HistoryMid:B.Runs core fe pcs(B.initial count(length pcs))(T.tasks mid)).
   {destruct(SourcePoolTimedProjection.step_projection _ _ _ _ _ _ H)as[Same|[a Base]].
    - rewrite Same;exact History.
    - apply(SourceDiagnosticPoolTaskSpawn.trans _ _ _ _ _ _ History);eapply B.more;[exact Base|constructor]. }
   destruct(IHRun middle Mid GoodMid(SourcePoolTimedInvariant.step _ _ _ _ _ _ Balanced H)HistoryMid)
   as[finalState[last[Last[Final GoodFinal]]]].
   exists finalState,(first++last);split;[exact(A.trans _ _ _ _ _ _ _ _ _ _ First Last)|split;assumption].
Qed.
End SourcePoolMonitoredTimedExecution.
Print Assumptions SourcePoolMonitoredTimedExecution.runs.
