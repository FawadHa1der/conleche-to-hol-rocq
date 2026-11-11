(** The actual successful source basis stage constructs one model carrying
    both the complete checker foundation and the accumulated concrete LFP
    presentations. The prior clauses are transported through that same
    model's actual growth, then the new package's derived clauses are added. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall EnvironmentGrowth SourceModelExtension SourceBasisStage SourceBasisFacts SourceBasisPreservation
  SourceInstalledInvariant SourceInstalledBasisGrowth SourceBasisResolution SourceDataInvariant
  SourceFoundation SourceReduceInvariant SourceTrackedBasis SourceBasisStored
  StoredContainerCoverage StoredPresentationVisibility StoredPresentationAppend.
Unset Implicit Arguments.
Module SourceStoredBasisTransition.
Import BlockInstallation.
Module F:=SourceFoundation.
Module I:=SourceInstalledInvariant.
Module BS:=SourceBasisStage.
Module PV:=StoredPresentationVisibility.
Lemma loaded:forall env kind out,BS.check env kind=ret out->SourceBasisFacts.Loaded out kind.
Proof.
  intros env kind out run;destruct(BS.run env kind out run)as[hp[hfresh ->]].
  intros ci hi;exact(SourceBasisPreservation.installed_contents(BS.declarations kind)env hfresh ci hi).
Qed.
Section Install.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Definition step:forall env(model:EnvModel env),F.Holds C M H env model->PV.Recorded C M H env(em_cval model)->
  forall kind next,BS.check env kind=ret next->
  {nextModel:EnvModel next & (F.Holds C M H next nextModel*PV.Recorded C M H next(em_cval nextModel))%type}.
Proof.
  intros env model old stored kind next run.
  pose proof(F.semantic C M H env model old)as sem.
  destruct(SourceInstalledBasisGrowth.install C M H env model sem kind next run)as[nextModel[hsem growth]].
  exists nextModel;split.
  - constructor.
    + exact hsem.
    + exact(SourceBasisResolution.install env kind next run
        (SourceDataInvariant.table_presence _ _(I.data C M H env model sem))(F.resolution C M H env model old)).
    + eapply SourceReduceInvariant.conservative;[exact growth|exact(F.reduce C M H env model old)|].
      intros c hn hs;destruct(BS.run env kind next run)as[hp[hfresh hout]].
      rewrite hout in hs;exact(SourceTrackedBasis.stored_reflect env kind c hs).
  - apply(StoredPresentationAppend.append C M H next(em_cval nextModel)).
    + exact(PV.transport C M H env next(em_cval model)(em_cval nextModel)
        (SourceModelExtension.grows _ _ _ _ growth)stored).
    + exact(SourceBasisStored.recorded C M H next nextModel hsem kind(loaded env kind next run)).
Defined.
Theorem step_blocks:forall env(model:EnvModel env)(old:F.Holds C M H env model)
  (stored:PV.Recorded C M H env(em_cval model))kind next(run:BS.check env kind=ret next),
  let result:=step env model old stored kind next run in
  StoredContainerCoverage.blocks C M H(em_cval(projT1 result))
    (PV.presentations C M H next(em_cval(projT1 result))(snd(projT2 result)))=
  StoredContainerCoverage.blocks C M H(em_cval model)(PV.presentations C M H env(em_cval model)stored)++
    SourceBasisStored.blocks C M H kind.
Proof.
  intros env model old stored kind next run;unfold step.
  destruct(SourceInstalledBasisGrowth.install C M H env model(F.semantic C M H env model old)kind next run)
    as[nextModel[hsem growth]];reflexivity.
Qed.
End Install.
End SourceStoredBasisTransition.
Print Assumptions SourceStoredBasisTransition.step.
