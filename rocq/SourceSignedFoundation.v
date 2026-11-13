(** The persistent stored foundation enriched with the typed former
    signatures and constructor readings consumed by nested containers.
    Installers construct every companion in the same returned model. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics EnvExtend
  BlockPositivity StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredContainerCoverage
  SourceFoundation SourceStoredFoundation StoredSignatureCoverage StoredPresentationVisibility
  SourceStoredOrdinary SourceModelExtension StoredConstructorReading StoredCtorCoverage StoredFormerLevels SourceEtaBuilder StoredConstructorRuntime.
Unset Implicit Arguments.
Module SourceSignedFoundation.
Section State.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Record State(env:Env)(model:EnvModel env):Type:={
  stored:SourceStoredFoundation.State C M H env model;
  signatures:StoredSignatureCoverage.Holds C M H(SourceStoredFoundation.blocks C M H env model stored)(em_cval model);
  former_syntax:StoredFormerSyntax.Coverage env(em_cval model)(SourceStoredFoundation.blocks C M H env model stored);
  constructor_readings:StoredCtorCoverage.Holds C M H env(SourceStoredFoundation.blocks C M H env model stored);
  former_levels:StoredFormerLevels.Coverage env(em_cval model)(SourceStoredFoundation.blocks C M H env model stored);
  eta_builders:SourceEtaBuilder.Holds env(em_cval model);
  constructor_runtime:StoredConstructorRuntime.Coverage C M H env(em_cval model)
    (SourceStoredFoundation.blocks C M H env model stored)
}.
Definition empty:State Env_empty(@EnvModel_empty V ST).
Proof.
  refine({|stored:=SourceStoredFoundation.empty C M H|}).
  - apply StoredSignatureCoverage.empty.
  - intros datum impossible;contradiction.
  - apply StoredCtorCoverage.empty.
  - intros datum impossible;contradiction.
  - apply SourceEtaBuilder.empty.
  - apply StoredConstructorRuntime.coverage_empty.
Defined.
Theorem container:forall env model(state:State env model)ctx,
  (forall n,BlockPositivity.ctxFind ctx n=Env_find env n)->forall n cv caps,
  Env_find env n=Some(CIInd cv caps)->Name_mem n(BlockPositivity.ctxNames ctx)=false->n<>quotName->
  exists datum m,In datum(SourceStoredFoundation.blocks C M H env model(stored env model state)) /\
    m<StoredLfpDatum.members datum /\StoredLfpDatum.member datum m=n /\
    StoredLfpDatum.Clause C M H datum(em_cval model) /\
    StoredFormerSignature.Holds C M H datum(em_cval model) /\
    StoredFormerSyntax.Holds env(em_cval model)datum /\
    StoredConstructorReading.Holds C M H datum env /\StoredContainerCoverage.BlockOk env ctx datum.
Proof.
  intros env model state ctx find n cv caps lookup outside notquot.
  pose proof(SourceStoredFoundation.cover C M H env model(stored env model state)ctx find)as cover.
  destruct(StoredContainerCoverage.external env ctx _ cover n cv caps lookup outside notquot)as[datum[recorded[m[bound name]]]].
  exists datum,m;split;[exact recorded|split;[exact bound|split;[exact name|split]]].
  - exact(StoredContainerCoverage.clauses C M H(em_cval model)
      (StoredPresentationVisibility.presentations C M H env(em_cval model)
        (SourceStoredFoundation.stored C M H env model(stored env model state)))datum recorded).
  - split;[exact(signatures env model state datum recorded)|split;
      [exact(former_syntax env model state datum recorded)|split;
        [exact(constructor_readings env model state datum recorded)|exact(StoredContainerCoverage.block_metadata env ctx _ cover datum recorded)]]].
Qed.
Definition ordinary:forall env(model:EnvModel env)next(nextModel:EnvModel next),
  State env model->SourceFoundation.Holds C M H next nextModel->
  SourceModelExtension.Holds env(em_cval model)next(em_cval nextModel)->
  (forall n cv caps,Env_find next n=Some(CIInd cv caps)->Env_find env n=Some(CIInd cv caps))->
  State next nextModel.
Proof.
  intros env model next nextModel old foundation growth back.
  refine({|stored:=SourceStoredOrdinary.preserve C M H env model next nextModel(stored env model old)foundation growth back|}).
  - change(StoredSignatureCoverage.Holds C M H(SourceStoredFoundation.blocks C M H env model(stored env model old))(em_cval nextModel)).
    eapply StoredSignatureCoverage.extension;[exact growth| |exact(signatures env model old)].
    intros datum hi;exact(StoredPresentationVisibility.visible C M H env(em_cval model)
      (SourceStoredFoundation.stored C M H env model(stored env model old))datum hi).
  - change(StoredFormerSyntax.Coverage next(em_cval nextModel)(SourceStoredFoundation.blocks C M H env model(stored env model old))).
    exact(StoredFormerSyntax.coverage_extension env(em_cval model)next(em_cval nextModel)_ growth(former_syntax env model old)).
  - change(StoredCtorCoverage.Holds C M H next(SourceStoredFoundation.blocks C M H env model(stored env model old))).
    exact(StoredCtorCoverage.extension C M H env next(SourceModelExtension.lookup _ _ _ _ growth)_
      (constructor_readings env model old)).
  - change(StoredFormerLevels.Coverage next(em_cval nextModel)(SourceStoredFoundation.blocks C M H env model(stored env model old))).
    exact(StoredFormerLevels.coverage_extension env(em_cval model)next(em_cval nextModel)_ growth(former_levels env model old)).
  - exact(SourceEtaBuilder.transfer env(em_cval model)next(em_cval nextModel)growth
      (fun n cv caps found eta=>back n cv caps found)(eta_builders env model old)).
  - change(StoredConstructorRuntime.Coverage C M H next(em_cval nextModel)
      (SourceStoredFoundation.blocks C M H env model(stored env model old))).
    exact(StoredConstructorRuntime.coverage_extension C M H env(em_cval model)next(em_cval nextModel)_ growth
      (constructor_runtime env model old)).
Defined.
End State.
End SourceSignedFoundation.
Print Assumptions SourceSignedFoundation.ordinary.
