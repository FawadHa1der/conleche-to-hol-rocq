(** The existing basis installer returns the same model and signed state;
    its exact appended block list carries constructed capability syntax. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockInstall
  SourceSignedFoundation SourceStoredFoundation SourceSignedBasis SourceCapableFoundation
  SourceStoredBasisTransition SourceBasisStage SourceBasisStored SourceBasisCapabilityTransition
  StoredPresentationVisibility StoredCapabilitySyntax StoredBasisModelGrowth SourceBasisCoverage.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCapableBasis.
Import BlockInstallation.
Section Basis.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Theorem signed_blocks:forall env(model:EnvModel env)(prior:SourceSignedFoundation.State C M H env model)
  kind next(run:SourceBasisStage.check env kind=ret next),
  let result:=SourceSignedBasis.step C M H env model prior kind next run in
  SourceStoredFoundation.blocks C M H next(projT1 result)
    (SourceSignedFoundation.stored C M H next(projT1 result)(projT2 result))=
  SourceStoredFoundation.blocks C M H env model(SourceSignedFoundation.stored C M H env model prior)++
    SourceBasisStored.blocks C M H kind.
Proof.
  intros env model prior kind next run.
  unfold SourceSignedBasis.step.
  generalize(StoredBasisModelGrowth.step C M H env model
    (SourceStoredFoundation.foundation C M H env model(SourceSignedFoundation.stored C M H env model prior))
    (SourceStoredFoundation.stored C M H env model(SourceSignedFoundation.stored C M H env model prior))kind next run).
  generalize(SourceStoredBasisTransition.step_blocks C M H env model
    (SourceStoredFoundation.foundation C M H env model(SourceSignedFoundation.stored C M H env model prior))
    (SourceStoredFoundation.stored C M H env model(SourceSignedFoundation.stored C M H env model prior))kind next run).
  destruct(SourceStoredBasisTransition.step C M H env model
    (SourceStoredFoundation.foundation C M H env model(SourceSignedFoundation.stored C M H env model prior))
    (SourceStoredFoundation.stored C M H env model(SourceSignedFoundation.stored C M H env model prior))kind next run)
    as[nextModel[foundation recorded]].
  intros order growth.
  destruct(SourceBasisCoverage.step C M H env kind next
    (SourceStoredFoundation.blocks C M H env model(SourceSignedFoundation.stored C M H env model prior))run
    (SourceStoredFoundation.constructor_names C M H env model(SourceSignedFoundation.stored C M H env model prior))
    (SourceStoredFoundation.families C M H env model(SourceSignedFoundation.stored C M H env model prior))
    (SourceStoredFoundation.metadata C M H env model(SourceSignedFoundation.stored C M H env model prior)))as[names[families metadata]].
  exact order.
Qed.
Definition step:forall env(model:EnvModel env),SourceCapableFoundation.State C M H env model->forall kind next,
  SourceBasisStage.check env kind=ret next->{nextModel:EnvModel next & SourceCapableFoundation.State C M H next nextModel}.
Proof.
  intros env model prior kind next run.
  pose(built:=SourceSignedBasis.step C M H env model(SourceCapableFoundation.signed C M H env model prior)kind next run).
  exists(projT1 built);refine({|SourceCapableFoundation.signed:=projT2 built|}).
  unfold built;rewrite signed_blocks.
  exact(SourceBasisCapabilityTransition.checked C M H env kind next _ run
    (SourceCapableFoundation.capabilities C M H env model prior)).
Defined.
End Basis.
End SourceCapableBasis.
Print Assumptions SourceCapableBasis.step.
