(** A checker foundation carrying its concrete, complete container
    presentations. The empty state and actual basis transitions construct
    this stronger state in the very same semantic model. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics EnvExtend
  BlockInstall BlockPositivity SourceFoundation SourceBasisStage SourceBasisStored SourceContainerNames
  StoredLfpDatum StoredContainerCoverage StoredContainerGrowth StoredCoverageTransport StoredPresentationVisibility
  SourceStoredBasisTransition SourceBasisCoverage StoredLevelSyntax SourceBasisLevelSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module SourceStoredFoundation.
Import BlockInstallation BlockPositivity.
Module F:=SourceFoundation.
Module Pn:=StoredContainerCoverage.
Module PV:=StoredPresentationVisibility.
Module T:=StoredCoverageTransport.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Record State(env:Env)(model:EnvModel env):Type:={
  foundation:F.Holds C M H env model;
  stored:PV.Recorded C M H env(em_cval model);
  constructor_names:StoredContainerGrowth.ConstructorNames env;
  families:T.AllFamilies env(Pn.blocks C M H(em_cval model)(PV.presentations C M H env(em_cval model)stored));
  metadata:T.Metadata env(Pn.blocks C M H(em_cval model)(PV.presentations C M H env(em_cval model)stored));
  widths:forall datum,In datum(Pn.blocks C M H(em_cval model)(PV.presentations C M H env(em_cval model)stored))->
    StoredLfpDatum.width datum=StoredLfpDatum.members datum;
  level_syntax:forall datum,In datum(Pn.blocks C M H(em_cval model)(PV.presentations C M H env(em_cval model)stored))->
    StoredLevelSyntax.Holds datum
}.
Definition blocks env model(state:State env model):=
  Pn.blocks C M H(em_cval model)(PV.presentations C M H env(em_cval model)(stored env model state)).
Definition empty:State Env_empty(@EnvModel_empty V ST).
Proof.
  unshelve refine({|foundation:=F.empty C M H;stored:=PV.empty C M H Env_empty _|}).
  - exact SourceContainerNames.empty.
  - exact(T.empty_families V).
  - exact(T.empty_metadata V).
  - intros datum impossible;contradiction.
  - intros datum impossible;contradiction.
Defined.
Theorem cover:forall env model(state:State env model)ctx,
  (forall n,ctxFind ctx n=Env_find env n)->Pn.Cover env ctx(blocks env model state).
Proof.
  intros env model state ctx find;apply(T.cover V env(blocks env model state));
    [exact(families env model state)|exact(metadata env model state)|exact find].
Qed.
Definition basis:forall env model,State env model->forall kind next,
  SourceBasisStage.check env kind=ret next->{nextModel:EnvModel next & State next nextModel}.
Proof.
  intros env model old kind next run.
  pose proof(SourceStoredBasisTransition.step_blocks C M H env model(foundation env model old)
    (stored env model old)kind next run)as hb.
  destruct(SourceStoredBasisTransition.step C M H env model(foundation env model old)
    (stored env model old)kind next run)as[nextModel[hfound hstored]]eqn:hr.
  change(Pn.blocks C M H(em_cval nextModel)(PV.presentations C M H next(em_cval nextModel)hstored)=
    blocks env model old++SourceBasisStored.blocks C M H kind)in hb.
  destruct(SourceBasisCoverage.step C M H env kind next(blocks env model old)run
    (constructor_names env model old)(families env model old)(metadata env model old))as[hn[hf hm]].
  exists nextModel;refine({|foundation:=hfound;stored:=hstored;constructor_names:=hn|}).
  - change(T.AllFamilies next(Pn.blocks C M H(em_cval nextModel)(PV.presentations C M H next(em_cval nextModel)hstored)));rewrite hb;exact hf.
  - change(T.Metadata next(Pn.blocks C M H(em_cval nextModel)(PV.presentations C M H next(em_cval nextModel)hstored)));rewrite hb;exact hm.
  - change(forall datum,In datum(Pn.blocks C M H(em_cval nextModel)(PV.presentations C M H next(em_cval nextModel)hstored))->
      StoredLfpDatum.width datum=StoredLfpDatum.members datum).
    rewrite hb;intros datum inside;apply in_app_iff in inside as[inside|inside].
    + exact(widths env model old datum inside).
    + exact(proj2(SourceBasisStored.shape C M H kind datum inside)).
  - change(forall datum,In datum(Pn.blocks C M H(em_cval nextModel)(PV.presentations C M H next(em_cval nextModel)hstored))->StoredLevelSyntax.Holds datum).
    rewrite hb;intros datum inside;apply in_app_iff in inside as[inside|inside].
    + exact(level_syntax env model old datum inside).
    + exact(SourceBasisLevelSyntax.holds C M H kind datum inside).
Defined.
End Foundation.
End SourceStoredFoundation.
Print Assumptions SourceStoredFoundation.basis.
