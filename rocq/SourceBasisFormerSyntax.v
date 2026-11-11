(** Exact telescope syntax for every recorded pinned basis former. Their
    frozen empty environment extends to any actual installation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BasisSyntax BlockParts StoredLfpDatum StoredZeroFamily StoredNatFamily StoredEqFamily
  StoredFormerSyntax SourceModelExtension ResolvedReading.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBasisFormerSyntax.
Module D:=StoredLfpDatum.
Module B:=BasisSyntax.
Section Basis.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Lemma empty_extension:forall env cval,SourceModelExtension.Holds Env_empty(fun _ _=>P.empty C M)env cval.
Proof.
  intros env cval;constructor.
  - intros n ci impossible;discriminate.
  - intros n impossible phi;change(false=true)in impossible;discriminate.
  - intros n i entry impossible;discriminate.
Qed.
Variables(env:Env)(cval:Name->(Name->nat)->V).
Theorem false_family:Env_find env falseName=Some B.falseRaw->
  StoredFormerSyntax.Holds env cval(StoredZeroFamily.datum C M falseName 0).
Proof.
  intro lookup;constructor;[apply empty_extension|intros;reflexivity|].
  intros m hm;assert(m=0)by(change(m<1)in hm;lia);subst m.
  exists(toConstantVal B.falseRaw);eexists;split;[exact lookup|repeat split;try reflexivity;intros;exists LZero;split;reflexivity].
Qed.
Theorem empty_family:Env_find env emptyName=Some B.emptyRaw->
  StoredFormerSyntax.Holds env cval(StoredZeroFamily.datum C M emptyName 1).
Proof.
  intro lookup;constructor;[apply empty_extension|intros;reflexivity|].
  intros m hm;assert(m=0)by(change(m<1)in hm;lia);subst m.
  exists(toConstantVal B.emptyRaw);eexists;split;[exact lookup|repeat split;try reflexivity;intros;exists(LSucc LZero);split;reflexivity].
Qed.
Theorem natural:Env_find env natName=Some B.natRaw->
  StoredFormerSyntax.Holds env cval(StoredNatFamily.datum C M natName natZeroName natSuccName).
Proof.
  intro lookup;constructor;[apply empty_extension|intros;reflexivity|].
  intros m hm;assert(m=0)by(change(m<1)in hm;lia);subst m.
  exists(toConstantVal B.natRaw);eexists;split;[exact lookup|repeat split;try reflexivity;intros;exists(LSucc LZero);split;reflexivity].
Qed.
Theorem equality:Env_find env eqName=Some B.eqRaw->
  StoredFormerSyntax.Holds env cval(StoredEqFamily.datum C M H eqName eqReflName B.u).
Proof.
  intro lookup;constructor;[apply empty_extension|intros;reflexivity|].
  intros m hm;assert(m=0)by(change(m<1)in hm;lia);subst m.
  exists(toConstantVal B.eqRaw);eexists;split;[exact lookup|repeat split;try reflexivity;intros;exists LZero;split;reflexivity].
Qed.
End Basis.
End SourceBasisFormerSyntax.
Print Assumptions SourceBasisFormerSyntax.equality.
