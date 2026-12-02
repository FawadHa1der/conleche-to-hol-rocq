(** Erase physical scheduler effects from the actual extended runtime.
    Locked reads are proved to preserve the entire worker/promise/record
    projection. Every other effect is an actual global step or stutter. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelRuntimeReadMachine SourceParallelRuntimeMachine
 SourceParallelCallerMachine SourcePromiseCallerLockedRead SourcePromiseCallerScheduler
 SourcePromiseFineSchedulerExecution SourcePromiseFineSchedulerProjection SourcePromiseFineGlobalExecution
 SourcePromiseClaimedScheduler SourcePromiseCallerAmbient.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelReadGlobalTrace.
Module R:=SourceParallelRuntimeReadMachine.
Module M:=SourceParallelCallerMachine.
Module C:=SourcePromiseCallerScheduler.
Module S:=SourcePromiseFineSchedulerExecution.
Module G:=SourcePromiseFineGlobalExecution.
Definition project(T:Type)s:=S.project(C.shared(M.caller T s)).
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem caller_one before after:C.Step mode fuel pins ds hash parts base gate jobs before after->
 S.project(C.shared after)=S.project(C.shared before) \/
 G.Step mode fuel pins ds hash parts(S.project(C.shared before))(S.project(C.shared after)).
Proof.
 intro Run;destruct(C.projected mode fuel pins ds hash parts base gate jobs before after Run)as[Same|Shared].
 - left;rewrite Same;reflexivity.
 - apply(SourcePromiseFineSchedulerProjection.one mode fuel pins ds hash parts base gate jobs).
   exact(SourcePromiseClaimedScheduler.actual mode fuel pins ds hash parts base gate jobs _ _ Shared).
Qed.
Theorem read owner before after value:SourcePromiseCallerLockedRead.Call ds hash base gate jobs owner before after value->
 S.project(C.shared after)=S.project(C.shared before).
Proof.
 intro Run;pose proof(SourcePromiseCallerLockedRead.records ds hash base gate jobs owner before after value Run)as Records.
 unfold S.project;rewrite Records;destruct Run as[physical[Call After]];subst after;reflexivity.
Qed.
Theorem one before after:R.Step T mode fuel pins ds hash parts base gate jobs before after->
 project T after=project T before \/ G.Step mode fuel pins ds hash parts(project T before)(project T after).
Proof.
 intro Run;destruct Run as[before after Actual|owner before after value Held Read].
 - destruct(SourceParallelRuntimeMachine.caller_one T mode fuel pins ds hash parts base gate jobs _ _ Actual)as[Same|Caller].
   + left;unfold project;rewrite Same;reflexivity.
   + exact(caller_one _ _ Caller).
 - left;destruct Read as[caller[Call After]];subst after;exact(read owner _ _ value Call).
Qed.
Lemma first before visits after:G.Trace mode fuel pins ds hash parts before visits after->In before visits.
Proof. intro Run;destruct Run;left;reflexivity. Qed.
Theorem projected before visits after:R.Trace T mode fuel pins ds hash parts base gate jobs before visits after->exists actual,
 G.Trace mode fuel pins ds hash parts(project T before)actual(project T after) /\
 forall endpoint,In endpoint visits->In(project T endpoint)actual.
Proof.
 intro Run;induction Run as[s|s mid visits out Step Rest IH].
 - exists[project T s];split;[constructor|intros endpoint[Same|Impossible];[subst endpoint;left;reflexivity|contradiction]].
 - destruct IH as[actual[Trace Visited]];destruct(one s mid Step)as[Same|Physical].
   + exists actual;split;[rewrite<-Same;exact Trace|].
     intros endpoint[Equal|Member];[subst endpoint;rewrite<-Same;eapply first;exact Trace|apply Visited;exact Member].
   + exists(project T s::actual);split;[eapply G.more;[exact Physical|exact Trace]|].
     intros endpoint[Equal|Member];[subst endpoint;left;reflexivity|right;apply Visited;exact Member].
Qed.
Theorem initialized stride programs visits after:
 R.Trace T mode fuel pins ds hash parts base gate jobs(M.initial T ds hash base gate jobs stride programs)visits after->exists actual,
 G.Trace mode fuel pins ds hash parts(G.initial(length ds))actual(project T after) /\
 forall endpoint,In endpoint visits->In(project T endpoint)actual.
Proof.
 intro Run;destruct(projected _ _ _ Run)as[actual[Trace Visited]];exists actual;split;[|exact Visited].
 change(G.Trace mode fuel pins ds hash parts(S.project(S.initial ds hash base gate jobs))actual(project T after))in Trace.
 rewrite SourcePromiseFineSchedulerProjection.initial in Trace;exact Trace.
Qed.
End Program.
End SourceParallelReadGlobalTrace.
Print Assumptions SourceParallelReadGlobalTrace.initialized.
