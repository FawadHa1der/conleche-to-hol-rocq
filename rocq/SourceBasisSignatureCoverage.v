(** All newly recorded basis blocks carry their typed former signatures
    in the exact installed model, in the same order as SourceBasisStored. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BasisSyntax SourceBasisFacts SourceBasisStored SourceBasisSignatures
  StoredSignatureCoverage StoredLfpDatum.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBasisSignatureCoverage.
Import BlockInstallation.
Section Basis.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Theorem loaded:forall env(model:EnvModel env)kind,SourceBasisFacts.Loaded env kind->
  StoredSignatureCoverage.Holds C M H(SourceBasisStored.blocks C M H kind)(em_cval model).
Proof.
  intros env model kind present datum member;destruct kind;cbn[SourceBasisStored.blocks]in member;
    try contradiction;destruct member as[<-|[]].
  - apply(SourceBasisSignatures.equality C M H env model);exact(present BasisSyntax.eqRaw(or_introl eq_refl)).
  - apply(SourceBasisSignatures.natural C M H env model);exact(present BasisSyntax.natRaw(or_introl eq_refl)).
  - apply(SourceBasisSignatures.empty_family C M H env model);exact(present BasisSyntax.emptyRaw(or_introl eq_refl)).
  - apply(SourceBasisSignatures.false_family C M H env model);exact(present BasisSyntax.falseRaw(or_introl eq_refl)).
Qed.
End Basis.
End SourceBasisSignatureCoverage.
Print Assumptions SourceBasisSignatureCoverage.loaded.
