(** The actual source dispatcher and fold retain stored container coverage
    for all ordinary/axiom/quotient arms and pinned inductive blocks.
    General blocks remain an explicit scope restriction here. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics EnvExtend
  BlockInstall CoreReduction CoreKnot SourcePins SourceCheckDecl SourceInductiveStage
  SourceStoredFoundation SourceStoredValues SourceStoredAxioms.
Import ListNotations.
Unset Implicit Arguments.
Module SourceStoredImmediate.
Import BlockInstallation CoreReduction CoreKnot.
Module S:=SourceStoredFoundation.
Definition Supported d:Prop:=match d with
  |DeclInd block _=>exists kind,SourcePins.basisPinHit block=Some kind
  |_=>True end.
Section State.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(fuel:nat)(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Let ops:=checkerOps(pureKnot mode fuel).
Hypothesis verified:verifiedChecks mode=true.
Theorem step:forall env(model:EnvModel env),S.State C M H env model->forall d next,
  Supported d->SourceCheckDecl.check mode ops pins env d=ret next->
  exists nextModel:EnvModel next,inhabited(S.State C M H next nextModel).
Proof.
  intros env model old d next supported run;destruct d as[cv|cv value hint|cv value|cv value|kind|block np|k cv].
  - exact(SourceStoredAxioms.step C M H fuel mode verified env model cv next old run).
  - exact(SourceStoredValues.definition C M H fuel mode verified env model old pins cv value hint next run).
  - destruct(SourceCheckDecl.theorem_run mode ops pins env cv value next run)as[hc hv].
    exact(SourceStoredValues.theorem_value C M H fuel mode verified env model old cv value next hc hv).
  - exact(SourceStoredValues.opaque C M H fuel mode verified env model old cv value next run).
  - destruct(S.basis C M H env model old kind next run)as[nextModel state];exists nextModel;constructor;exact state.
  - destruct supported as[kind hk];cbn[SourceCheckDecl.check]in run;unfold SourceInductiveStage.inductive in run;rewrite hk in run.
    destruct(S.basis C M H env model old kind next run)as[nextModel state];exists nextModel;constructor;exact state.
  - destruct(SourceInductiveStage.quotient_run env k cv next run)as[hp[[hk hb]|[hk he]]].
    + destruct(S.basis C M H env model old BasisQuot next hb)as[nextModel state];exists nextModel;constructor;exact state.
    + subst next;exists model;constructor;exact old.
Qed.
Theorem fold:forall ds env(model:EnvModel env)next,
  S.State C M H env model->Forall Supported ds->SourceCheckDecl.fold mode ops pins env ds=ret next->
  exists nextModel:EnvModel next,inhabited(S.State C M H next nextModel).
Proof.
  induction ds as[|d ds ih];intros env model next old supported run.
  - inversion run;subst next;exists model;constructor;exact old.
  - inversion supported as[|x xs hd hds];subst x xs;apply bind_ok in run as[mid[hdRun rest]].
    destruct(step env model old d mid hd hdRun)as[midModel[midState]].
    exact(ih mid midModel next midState hds rest).
Qed.
Theorem empty_start:forall ds next,Forall Supported ds->SourceCheckDecl.checkDeclsPure mode ops pins ds=ret next->
  exists nextModel:EnvModel next,inhabited(S.State C M H next nextModel).
Proof.
  intros ds next supported run;exact(fold ds Env_empty(@EnvModel_empty V ST)next(S.empty C M H)supported run).
Qed.
End State.
End SourceStoredImmediate.
Print Assumptions SourceStoredImmediate.empty_start.
