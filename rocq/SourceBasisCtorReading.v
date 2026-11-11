(** Full constructor-reading companions for the pinned basis blocks.
    Empty families have no constructors; Nat and Eq use their exact
    canonical raw telescopes and actual installed declaration lookups. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BasisSyntax BlockParts BlockInstall BlockPositivity FormerCheckFacts StoredLfpDatum
  StoredZeroFamily StoredNatFamily StoredEqFamily StoredConstructorReading NormalTeleAcc.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBasisCtorReading.
Import BlockInstallation BlockPositivity.
Section Basis.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variable env:Env.
Theorem zero:forall name level,StoredConstructorReading.Holds C M H(StoredZeroFamily.datum C M name level)env.
Proof. intros;constructor;[reflexivity|intros c inside j below;change(j<0)in below;lia]. Qed.
Local Abbreviation natural:=(StoredNatFamily.datum C M natName natZeroName natSuccName).
Hypothesis nat_lookup:Env_find env natName=Some BasisSyntax.natRaw.
Hypothesis zero_lookup:Env_find env natZeroName=Some BasisSyntax.natZeroRaw.
Hypothesis succ_lookup:Env_find env natSuccName=Some BasisSyntax.natSuccRaw.
Lemma nat_holes:StoredConstructorReading.HoleTypes natural env 0[ESort(LSucc LZero)].
Proof.
  split;[reflexivity|intros m inside;assert(m=0)by(change(m<1)in inside;lia);subst m].
  exists(toConstantVal BasisSyntax.natRaw);eexists;exists(ESort(LSucc LZero));split;[exact nat_lookup|split;reflexivity].
Qed.
Lemma zero_entry:StoredConstructorReading.Entry C M H natural env 0 0(toConstantVal BasisSyntax.natZeroRaw)0 0.
Proof.
  constructor.
  - exact zero_lookup.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - change(isSome(Env_find env natName)=true);rewrite nat_lookup;reflexivity.
  - intros m inside;assert(m=0)by(change(m<1)in inside;lia);subst m.
    exists(toConstantVal BasisSyntax.natRaw);eexists;split;[exact nat_lookup|reflexivity].
  - intros psi rho sat;exact I.
  - exists(EFVar 0(ESort LZero));split;[reflexivity|split;[reflexivity|]].
    intro psi;split;[reflexivity|split;[reflexivity|exists[],[ESort(LSucc LZero)];split;[reflexivity|split;[reflexivity|split]]]].
    + exact nat_holes.
    + exact I.
  - intros crest run;change(Some(EFVar 0(ESort LZero))=Some crest)in run;inversion run;reflexivity.
Qed.
Lemma succ_entry:StoredConstructorReading.Entry C M H natural env 0 1(toConstantVal BasisSyntax.natSuccRaw)0 1.
Proof.
  constructor.
  - exact succ_lookup.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - change((isSome(Env_find env natName)&&isSome(Env_find env natName))=true);rewrite nat_lookup;reflexivity.
  - intros m inside;assert(m=0)by(change(m<1)in inside;lia);subst m.
    exists(toConstantVal BasisSyntax.natRaw);eexists;split;[exact nat_lookup|reflexivity].
  - intros psi rho sat;exact I.
  - exists(EForall(EFVar 0(ESort LZero))(EFVar 0(ESort LZero)));split;[reflexivity|split;[reflexivity|]].
    intro psi;split;[reflexivity|split;[reflexivity|exists[EBVar 0],[ESort(LSucc LZero)];split;[reflexivity|split;[reflexivity|split]]]].
    + exact nat_holes.
    + split;[intros rho rho' related;split;reflexivity|exact I].
  - intros crest run;change(Some(EForall(EFVar 0(ESort LZero))(EFVar 0(ESort LZero)))=Some crest)in run;
      inversion run;reflexivity.
Qed.
Theorem nat_family:StoredConstructorReading.Holds C M H natural env.
Proof.
  constructor;[reflexivity|].
  intros c inside j below;assert(c=0)by(change(c<1)in inside;lia);subst c.
  change(j<2)in below;destruct j as[|[|j]];[| |lia].
  - exists(toConstantVal BasisSyntax.natZeroRaw),0,0;exact zero_entry.
  - exists(toConstantVal BasisSyntax.natSuccRaw),0,1;exact succ_entry.
Qed.
Local Abbreviation equality:=(StoredEqFamily.datum C M H eqName eqReflName BasisSyntax.u).
Hypothesis eq_lookup:Env_find env eqName=Some BasisSyntax.eqRaw.
Hypothesis refl_lookup:Env_find env eqReflName=Some BasisSyntax.eqReflRaw.
Lemma eq_holes:StoredConstructorReading.HoleTypes equality env 2[EForall(EBVar 1)(ESort LZero)].
Proof.
  split;[reflexivity|intros m inside;assert(m=0)by(change(m<1)in inside;lia);subst m].
  exists(toConstantVal BasisSyntax.eqRaw);eexists;exists(EForall(EFVar 0(ESort LZero))(ESort LZero));split.
  - exact eq_lookup.
  - split;reflexivity.
Qed.
Lemma refl_entry:StoredConstructorReading.Entry C M H equality env 0 0(toConstantVal BasisSyntax.eqReflRaw)2 0.
Proof.
  constructor.
  - exact refl_lookup.
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - cbn[BasisSyntax.eqReflRaw BasisSyntax.ap3 BasisSyntax.ap2 toConstantVal cv_type constsResolve resolved];unfold resolved;rewrite eq_lookup;reflexivity.
  - intros m inside;assert(m=0)by(change(m<1)in inside;lia);subst m.
    exists(toConstantVal BasisSyntax.eqRaw);eexists;split;[exact eq_lookup|reflexivity].
  - intros psi rho sat;exact sat.
  - exists(EApp(EFVar 2(ESort LZero))(EFVar 1(ESort LZero)));split;[reflexivity|split;[reflexivity|]].
    intro psi;split;[reflexivity|split;[reflexivity|exists[],[EForall(EBVar 1)(ESort LZero)];split;[reflexivity|split;[reflexivity|split]]]].
    + exact eq_holes.
    + exact I.
  - intros crest run;change(Some(EApp(EFVar 2(ESort LZero))(EFVar 1(ESort LZero)))=Some crest)in run;
      inversion run;reflexivity.
Qed.
Theorem eq_family:StoredConstructorReading.Holds C M H equality env.
Proof.
  constructor;[reflexivity|intros c inside j below].
  assert(c=0)by(change(c<1)in inside;lia);subst c.
  assert(j=0)by(change(j<1)in below;lia);subst j.
  exists(toConstantVal BasisSyntax.eqReflRaw),2,0;exact refl_entry.
Qed.
End Basis.
End SourceBasisCtorReading.
Print Assumptions SourceBasisCtorReading.eq_family.
Print Assumptions SourceBasisCtorReading.nat_family.
