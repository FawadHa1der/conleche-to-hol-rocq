(** Basis and quotient package installation preserves the complete general
    foundation and the previously certified opaque identities. *)
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall EnvironmentGrowth SourceBasisStage SourceInstalledInvariant SourceInstalledBasis
  SourceInstalledBasisGrowth SourceInstalledResolution SourceBasisResolution SourceDataInvariant
  SourceFoundation SourceReduceInvariant SourceTrackedBasis.
Unset Implicit Arguments.
Module SourceFoundationBasis.
Import BlockInstallation.
Section Basis.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Theorem step:forall env(model:EnvModel env),SourceFoundation.Holds C M H env model->forall kind next,
  SourceBasisStage.check env kind=ret next->exists nextModel:EnvModel next,SourceFoundation.Holds C M H next nextModel.
Proof.
  intros env model old kind next hr;pose proof(SourceFoundation.semantic C M H env model old)as sem.
  destruct(SourceInstalledBasisGrowth.install C M H env model sem kind next hr)as[nextModel[hsem hg]].
  exists nextModel;constructor.
  - exact hsem.
  - exact(SourceBasisResolution.install env kind next hr
      (SourceDataInvariant.table_presence _ _(SourceInstalledInvariant.data C M H env model sem))
      (SourceFoundation.resolution C M H env model old)).
  - eapply SourceReduceInvariant.conservative;[exact hg|exact(SourceFoundation.reduce C M H env model old)|].
    intros c hn hs;destruct(SourceBasisStage.run env kind next hr)as[hp[hfresh hout]].
    rewrite hout in hs;exact(SourceTrackedBasis.stored_reflect env kind c hs).
Qed.
End Basis.
End SourceFoundationBasis.
Print Assumptions SourceFoundationBasis.step.
