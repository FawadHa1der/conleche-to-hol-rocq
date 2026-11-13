(** The executed basis installation preserves old capability provenance
    and appends the exact newly loaded basis presentations. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax BlockInstall
  SourceBasisStage SourceBasisPreservation SourceBasisStored StoredLfpDatum
  StoredCapabilitySyntax SourceBasisCapabilitySyntax.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBasisCapabilityTransition.
Import BlockInstallation.
Section Basis.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Theorem checked:forall env kind next(blocks:list(StoredLfpDatum.Data V)),
  SourceBasisStage.check env kind=ret next->StoredCapabilitySyntax.Coverage env blocks->
  StoredCapabilitySyntax.Coverage next(blocks++SourceBasisStored.blocks C M H kind).
Proof.
  intros env kind next blocks run old.
  destruct(SourceBasisStage.run env kind next run)as[present[fresh ->]].
  apply StoredCapabilitySyntax.append.
  - exact(StoredCapabilitySyntax.coverage_extension env _
      (SourceBasisPreservation.installed_keeps(SourceBasisStage.declarations kind)env fresh)blocks old).
  - apply(SourceBasisCapabilitySyntax.loaded C M H _ kind).
    exact(SourceBasisPreservation.installed_contents(SourceBasisStage.declarations kind)env fresh).
Qed.
End Basis.
End SourceBasisCapabilityTransition.
Print Assumptions SourceBasisCapabilityTransition.checked.
