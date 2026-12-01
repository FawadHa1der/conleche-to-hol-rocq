(** Erasing scheduler, wait-cell and mutex steps preserves every visited
    projected endpoint, even when several such steps are stuttering. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseFineSchedulerExecution SourcePromiseFineSchedulerProjection SourcePromiseFineGlobalExecution.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseFineSchedulerTrace.
Module S:=SourcePromiseFineSchedulerExecution.
Module G:=SourcePromiseFineGlobalExecution.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem first s visits out:G.Trace mode fuel pins ds hash parts s visits out->In s visits.
Proof. intro Run;destruct Run;left;reflexivity. Qed.
Theorem projected s visits out:S.Trace mode fuel pins ds hash parts base gate jobs s visits out->exists actual,
 G.Trace mode fuel pins ds hash parts(S.project s)actual(S.project out) /\
 forall endpoint,In endpoint visits->In(S.project endpoint)actual.
Proof.
 intro Run;induction Run as[s|s mid visits out Step Rest IH].
 - exists[S.project s];split;[constructor|intros endpoint[Same|Impossible];[subst endpoint;left;reflexivity|contradiction]].
 - destruct IH as[actual[Trace Visited]].
   destruct(SourcePromiseFineSchedulerProjection.one mode fuel pins ds hash parts base gate jobs s mid Step)as[Same|Physical].
   + exists actual;split;[rewrite<-Same;exact Trace|].
     intros endpoint[Equal|Member].
     * subst endpoint;rewrite<-Same;eapply first;exact Trace.
     * apply Visited;exact Member.
   + exists(S.project s::actual);split;[eapply G.more;[exact Physical|exact Trace]|].
     intros endpoint[Equal|Member];[subst endpoint;left;reflexivity|right;apply Visited;exact Member].
Qed.
Theorem initialized visits out:S.Trace mode fuel pins ds hash parts base gate jobs(S.initial ds hash base gate jobs)visits out->exists actual,
 G.Trace mode fuel pins ds hash parts(G.initial(length ds))actual(S.project out) /\
 forall endpoint,In endpoint visits->In(S.project endpoint)actual.
Proof.
 intro Run;destruct(projected _ _ _ Run)as[actual[Trace Visits]];exists actual;split;[|exact Visits].
 rewrite SourcePromiseFineSchedulerProjection.initial in Trace;exact Trace.
Qed.
End Program.
End SourcePromiseFineSchedulerTrace.
