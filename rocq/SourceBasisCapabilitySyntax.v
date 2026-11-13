(** Exact sort-zero and K capability syntax for the loaded primitive
    families. Equality's K capability names its sole nullary constructor. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BasisSyntax BlockInstall SourceBasisFacts SourceBasisStored StoredLfpDatum
  StoredZeroFamily StoredNatFamily StoredEqFamily StoredCapabilitySyntax.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBasisCapabilitySyntax.
Import BlockInstallation.
Section Basis.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Theorem false_family:forall env,Env_find env falseName=Some BasisSyntax.falseRaw->
  StoredCapabilitySyntax.Holds env(StoredZeroFamily.datum C M falseName 0).
Proof.
  intros env lookup m member;assert(m=0)by(change(m<1)in member;lia);subst m.
  exists(toConstantVal BasisSyntax.falseRaw);eexists;split;[exact lookup|split].
  - exists LZero;repeat split;reflexivity.
  - discriminate.
Qed.
Theorem empty_family:forall env,Env_find env emptyName=Some BasisSyntax.emptyRaw->
  StoredCapabilitySyntax.Holds env(StoredZeroFamily.datum C M emptyName 1).
Proof.
  intros env lookup m member;assert(m=0)by(change(m<1)in member;lia);subst m.
  exists(toConstantVal BasisSyntax.emptyRaw);eexists;split;[exact lookup|split].
  - exists(LSucc LZero);repeat split;reflexivity.
  - discriminate.
Qed.
Theorem natural:forall env,Env_find env natName=Some BasisSyntax.natRaw->
  StoredCapabilitySyntax.Holds env(StoredNatFamily.datum C M natName natZeroName natSuccName).
Proof.
  intros env lookup m member;assert(m=0)by(change(m<1)in member;lia);subst m.
  exists(toConstantVal BasisSyntax.natRaw);eexists;split;[exact lookup|split].
  - exists(LSucc LZero);repeat split;reflexivity.
  - discriminate.
Qed.
Theorem equality:forall env,Env_find env eqName=Some BasisSyntax.eqRaw->
  Env_find env eqReflName=Some BasisSyntax.eqReflRaw->
  StoredCapabilitySyntax.Holds env(StoredEqFamily.datum C M H eqName eqReflName BasisSyntax.u).
Proof.
  intros env lookup ctor m member;assert(m=0)by(change(m<1)in member;lia);subst m.
  exists(toConstantVal BasisSyntax.eqRaw);eexists;split;[exact lookup|split].
  - exists LZero;repeat split;reflexivity.
  - intro;split;[reflexivity|exists(toConstantVal BasisSyntax.eqReflRaw);exact ctor].
Qed.
Theorem loaded:forall env kind,SourceBasisFacts.Loaded env kind->
  StoredCapabilitySyntax.Coverage env(SourceBasisStored.blocks C M H kind).
Proof.
  intros env kind present datum member;destruct kind;cbn[SourceBasisStored.blocks]in member;
    try contradiction;destruct member as[<-|[]].
  - apply equality.
    + exact(present BasisSyntax.eqRaw(or_introl eq_refl)).
    + exact(present BasisSyntax.eqReflRaw(or_intror(or_introl eq_refl))).
  - apply natural;exact(present BasisSyntax.natRaw(or_introl eq_refl)).
  - apply empty_family;exact(present BasisSyntax.emptyRaw(or_introl eq_refl)).
  - apply false_family;exact(present BasisSyntax.falseRaw(or_introl eq_refl)).
Qed.
End Basis.
End SourceBasisCapabilitySyntax.
Print Assumptions SourceBasisCapabilitySyntax.loaded.
