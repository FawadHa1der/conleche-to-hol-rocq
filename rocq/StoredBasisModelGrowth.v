(** The concrete model returned by the stored basis installer preserves
    old named values and readings. This exposes its existing witness,
    allowing typed signatures to follow the same recorded state. *)
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall SourceFoundation SourceStoredBasisTransition SourceInstalledBasisGrowth
  StoredPresentationVisibility SourceBasisStage SourceModelExtension.
Unset Implicit Arguments.
Module StoredBasisModelGrowth.
Import BlockInstallation.
Section Growth.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Theorem step:forall env(model:EnvModel env)(old:SourceFoundation.Holds C M H env model)
  (recorded:StoredPresentationVisibility.Recorded C M H env(em_cval model))kind next
  (run:SourceBasisStage.check env kind=ret next),
  SourceModelExtension.Holds env(em_cval model)next
    (em_cval(projT1(SourceStoredBasisTransition.step C M H env model old recorded kind next run))).
Proof.
  intros env model old recorded kind next run;unfold SourceStoredBasisTransition.step.
  destruct(SourceInstalledBasisGrowth.install C M H env model(SourceFoundation.semantic C M H env model old)kind next run)
    as[nextModel[installed growth]].
  exact(SourceModelExtension.grows _ _ _ _ growth).
Qed.
End Growth.
End StoredBasisModelGrowth.
Print Assumptions StoredBasisModelGrowth.step.
