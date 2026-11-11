(** All newly recorded basis blocks carry their exact former syntax
    in the exact installed model, in the same order as SourceBasisStored. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BasisSyntax SourceBasisFacts SourceBasisStored SourceBasisFormerSyntax
  StoredFormerSyntax StoredLfpDatum.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBasisSyntaxCoverage.
Import BlockInstallation.
Section Basis.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Theorem loaded:forall env(model:EnvModel env)kind,SourceBasisFacts.Loaded env kind->
  StoredFormerSyntax.Coverage env(em_cval model)(SourceBasisStored.blocks C M H kind).
Proof.
  intros env model kind present datum member;destruct kind;cbn[SourceBasisStored.blocks]in member;
    try contradiction;destruct member as[<-|[]].
  - apply(SourceBasisFormerSyntax.equality C M H env(em_cval model));exact(present BasisSyntax.eqRaw(or_introl eq_refl)).
  - apply(SourceBasisFormerSyntax.natural C M env(em_cval model));exact(present BasisSyntax.natRaw(or_introl eq_refl)).
  - apply(SourceBasisFormerSyntax.empty_family C M env(em_cval model));exact(present BasisSyntax.emptyRaw(or_introl eq_refl)).
  - apply(SourceBasisFormerSyntax.false_family C M env(em_cval model));exact(present BasisSyntax.falseRaw(or_introl eq_refl)).
Qed.
End Basis.
End SourceBasisSyntaxCoverage.
Print Assumptions SourceBasisSyntaxCoverage.loaded.
