(** The common execution projects to the checked fine scheduler and the
    interleaved live machine. Stuttering effects are removed, while every
    original endpoint remains present in the corresponding projection. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourceParallelEffectMachine SourcePromiseFineSchedulerExecution
 SourcePromiseFineSchedulerTraceJoin SourceLiveMachine SourceLiveMachineInvariant.
Import ListNotations.
Unset Implicit Arguments.
Module SourceParallelEffectProjection.
Module M:=SourceParallelEffectMachine.
Module S:=SourcePromiseFineSchedulerExecution.
Module L:=SourceLiveMachine.
Section Program.
Context(T:Type).
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(base:SourceDeferredBase.SourceDeferredBase.BaseIdx)(gate jobs:nat).
Theorem shared_one before after:M.Step T mode fuel pins ds hash parts base gate jobs before after->
 M.shared T after=M.shared T before \/ S.Step mode fuel pins ds hash parts base gate jobs(M.shared T before)(M.shared T after).
Proof. intro Step;destruct Step;try(left;reflexivity);right;exact H. Qed.
Theorem live_one before after:M.Step T mode fuel pins ds hash parts base gate jobs before after->
 M.live T after=M.live T before \/ L.Step T(M.live T before)(M.live T after).
Proof. intro Step;destruct Step;try(left;reflexivity);right;exact H. Qed.
Theorem shared before visits after:M.Trace T mode fuel pins ds hash parts base gate jobs before visits after->exists projected,
 S.Trace mode fuel pins ds hash parts base gate jobs(M.shared T before)projected(M.shared T after) /\
 (forall endpoint,In endpoint visits->In(M.shared T endpoint)projected).
Proof.
 intro Run;induction Run as[s|s mid visits out First Rest IH].
 - exists[M.shared T s];split;[constructor|intros endpoint[Equal|Impossible];[subst endpoint;left;reflexivity|contradiction]].
 - destruct IH as[projected[Trace Retained]].
   destruct(shared_one s mid First)as[Same|Step].
   + exists projected;split;[rewrite<-Same;exact Trace|].
     intros endpoint[Equal|Inside];[subst endpoint;rewrite<-Same;eapply SourcePromiseFineSchedulerTraceJoin.first;exact Trace|apply Retained;exact Inside].
   + exists(M.shared T s::projected);split;[eapply S.more;[exact Step|exact Trace]|].
     intros endpoint[Equal|Inside];[subst endpoint;left;reflexivity|right;apply Retained;exact Inside].
Qed.
Lemma live_first before visits after:L.Trace T before visits after->In before visits.
Proof. intro Run;destruct Run;left;reflexivity. Qed.
Theorem live before visits after:M.Trace T mode fuel pins ds hash parts base gate jobs before visits after->exists projected,
 L.Trace T(M.live T before)projected(M.live T after) /\
 (forall endpoint,In endpoint visits->In(M.live T endpoint)projected).
Proof.
 intro Run;induction Run as[s|s mid visits out First Rest IH].
 - exists[M.live T s];split;[constructor|intros endpoint[Equal|Impossible];[subst endpoint;left;reflexivity|contradiction]].
 - destruct IH as[projected[Trace Retained]].
   destruct(live_one s mid First)as[Same|Step].
   + exists projected;split;[rewrite<-Same;exact Trace|].
     intros endpoint[Equal|Inside];[subst endpoint;rewrite<-Same;eapply live_first;exact Trace|apply Retained;exact Inside].
   + exists(M.live T s::projected);split;[eapply L.more;[exact Step|exact Trace]|].
     intros endpoint[Equal|Inside];[subst endpoint;left;reflexivity|right;apply Retained;exact Inside].
Qed.
End Program.
End SourceParallelEffectProjection.
