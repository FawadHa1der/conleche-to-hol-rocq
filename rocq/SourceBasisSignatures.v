(** The actual pinned former records provide the stored typed signatures
    directly from EnvModel typing. No agreement or assumed value equation
    is needed to recover their parameter and index domains. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BasisSyntax BlockParts StoredLfpDatum StoredZeroFamily StoredNatFamily StoredEqFamily StoredFormerSignature.
Import ListNotations.
Unset Implicit Arguments.
Module SourceBasisSignatures.
Module D:=StoredLfpDatum.
Module B:=BasisSyntax.
Section Basis.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env).
Theorem false_family:Env_find env falseName=Some B.falseRaw->
  StoredFormerSignature.Holds C M H(StoredZeroFamily.datum C M falseName 0)(em_cval model).
Proof.
  intros hf m hm psi rho;assert(m=0)by(change(m<1)in hm;lia);subst m.
  destruct(@Env_find_In _ _ _ hf)as[hin hn].
  exists(ESort LZero);exact(em_mem model B.falseRaw hin psi rho).
Qed.
Theorem empty_family:Env_find env emptyName=Some B.emptyRaw->
  StoredFormerSignature.Holds C M H(StoredZeroFamily.datum C M emptyName 1)(em_cval model).
Proof.
  intros hf m hm psi rho;assert(m=0)by(change(m<1)in hm;lia);subst m.
  destruct(@Env_find_In _ _ _ hf)as[hin hn].
  exists(ESort(LSucc LZero));exact(em_mem model B.emptyRaw hin psi rho).
Qed.
Theorem natural:Env_find env natName=Some B.natRaw->
  StoredFormerSignature.Holds C M H(StoredNatFamily.datum C M natName natZeroName natSuccName)(em_cval model).
Proof.
  intros hf m hm psi rho;assert(m=0)by(change(m<1)in hm;lia);subst m.
  destruct(@Env_find_In _ _ _ hf)as[hin hn].
  exists(ESort(LSucc LZero));exact(em_mem model B.natRaw hin psi rho).
Qed.
Theorem equality:Env_find env eqName=Some B.eqRaw->
  StoredFormerSignature.Holds C M H(StoredEqFamily.datum C M H eqName eqReflName B.u)(em_cval model).
Proof.
  intros hf m hm psi rho;assert(m=0)by(change(m<1)in hm;lia);subst m.
  destruct(@Env_find_In _ _ _ hf)as[hin hn].
  exists(ESort LZero);exact(em_mem model B.eqRaw hin psi rho).
Qed.
End Basis.
End SourceBasisSignatures.
Print Assumptions SourceBasisSignatures.equality.
