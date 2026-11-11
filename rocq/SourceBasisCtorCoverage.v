(** Every actually loaded basis block has its complete constructed
    constructor-reading companion, in SourceBasisStored's exact order. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BasisSyntax SourceBasisFacts SourceBasisStored SourceBasisCtorReading
  StoredCtorCoverage StoredLfpDatum.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBasisCtorCoverage.
Import BlockInstallation.
Section Basis.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Theorem loaded:forall env kind,SourceBasisFacts.Loaded env kind->
  StoredCtorCoverage.Holds C M H env(SourceBasisStored.blocks C M H kind).
Proof.
  intros env kind present datum member;destruct kind;cbn[SourceBasisStored.blocks]in member;
    try contradiction;destruct member as[<-|[]].
  - apply(SourceBasisCtorReading.eq_family C M H env).
    + exact(present BasisSyntax.eqRaw(or_introl eq_refl)).
    + exact(present BasisSyntax.eqReflRaw(or_intror(or_introl eq_refl))).
  - apply(SourceBasisCtorReading.nat_family C M H env).
    + exact(present BasisSyntax.natRaw(or_introl eq_refl)).
    + exact(present BasisSyntax.natZeroRaw(or_intror(or_introl eq_refl))).
    + exact(present BasisSyntax.natSuccRaw(or_intror(or_intror(or_introl eq_refl)))).
  - apply SourceBasisCtorReading.zero.
  - apply SourceBasisCtorReading.zero.
Qed.
End Basis.
End SourceBasisCtorCoverage.
Print Assumptions SourceBasisCtorCoverage.loaded.
