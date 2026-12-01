(** Concatenate actual effect executions while retaining every visited
    endpoint; their shared boundary is included once. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePromiseFineSchedulerExecution.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseFineSchedulerTraceJoin.
Module S:=SourcePromiseFineSchedulerExecution.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem first s visits out:S.Trace mode fuel pins ds hash parts base gate jobs s visits out->In s visits.
Proof. intro Run;destruct Run;left;reflexivity. Qed.
Theorem last s visits out:S.Trace mode fuel pins ds hash parts base gate jobs s visits out->In out visits.
Proof. intro Run;induction Run;[left;reflexivity|right;exact IHRun]. Qed.
Theorem append s firstVisits mid:S.Trace mode fuel pins ds hash parts base gate jobs s firstVisits mid->
 forall secondVisits out,S.Trace mode fuel pins ds hash parts base gate jobs mid secondVisits out->exists visits,
 S.Trace mode fuel pins ds hash parts base gate jobs s visits out /\
 (forall endpoint,In endpoint firstVisits->In endpoint visits) /\
 (forall endpoint,In endpoint secondVisits->In endpoint visits).
Proof.
 intro Run;induction Run as[s|s next firstVisits mid Step Rest IH];intros secondVisits out Tail.
 - exists secondVisits;split;[exact Tail|split].
   + intros endpoint[Equal|Impossible];[subst endpoint;eapply first;exact Tail|contradiction].
   + intros endpoint Member;exact Member.
 - destruct(IH secondVisits out Tail)as[visits[Actual[First Second]]].
   exists(s::visits);split;[eapply S.more;[exact Step|exact Actual]|split].
   + intros endpoint[Equal|Member];[left;exact Equal|right;apply First;exact Member].
   + intros endpoint Member;right;apply Second;exact Member.
Qed.
End Program.
End SourcePromiseFineSchedulerTraceJoin.
