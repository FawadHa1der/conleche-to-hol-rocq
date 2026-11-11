(** Concrete typed former signatures for the stored zero, natural-number
    and equality families. Only the actual named basis value equations
    are inputs; every telescope typing obligation is proved here. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts Omega NatModel EqModel StoredLfpDatum StoredZeroFamily StoredNatFamily StoredEqFamily StoredFormerSignature.
Import ListNotations.
Unset Implicit Arguments.
Module StoredBasisSignatures.
Module D:=StoredLfpDatum.
Section Basis.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Theorem zero:forall name level cval,(forall psi,cval name psi=P.empty C M)->
  StoredFormerSignature.Holds C M H(StoredZeroFamily.datum C M name level)cval.
Proof.
  intros name level cval value m hm psi rho;assert(m=0)by(change(m<1)in hm;lia);subst m.
  exists(ESort LZero);split;[exact I|change(cval name psi ∈ˢ typeU 0);rewrite value].
  assert(he:P.empty C M=empty).
  { apply(P.ext H);intro x;split;intro hx;exfalso;
      [exact(P.not_mem_empty M H x hx)|exact(@not_mem_empty V ST x hx)]. }
  rewrite he;apply empty_mem_typeU.
Qed.
Theorem natural:forall name zeroName succName cval,(forall psi,cval name psi=Ordinals.omega C M)->
  StoredFormerSignature.Holds C M H(StoredNatFamily.datum C M name zeroName succName)cval.
Proof.
  intros name zeroName succName cval value m hm psi rho;assert(m=0)by(change(m<1)in hm;lia);subst m.
  exists(ESort(LSucc LZero));split;[exact I|change(cval name psi ∈ˢ typeU 1);rewrite value].
  exact(@NatValues.omega_mem_typeU V C M H 1 ltac:(discriminate)).
Qed.
Theorem equality:forall name ctor level cval,(forall psi,cval name psi=@EqValues.eqV V C M H(Level_eval psi level))->
  StoredFormerSignature.Holds C M H(StoredEqFamily.datum C M H name ctor level)cval.
Proof.
  intros name ctor level cval value m hm psi rho;assert(m=0)by(change(m<1)in hm;lia);subst m.
  exists(ESort LZero);split.
  - change(WellDenoted(fun _ _=>P.empty C M)Env_empty psi rho
      (EForall(ESort level)(EForall(EBVar 0)(EForall(EBVar 1)(ESort LZero))))).
    cbn[WellDenoted interp push];split;[exact I|split;[apply IsTy_typeU|split]].
    + intros A hA;split;[exact I|split;[exact(IsTy_of_mem_typeU hA)|split]].
      * intros a ha;split;[exact I|split;[exact(IsTy_of_mem_typeU hA)|split;[intros;exact I|intros;apply IsTy_typeU]]].
      * intros;apply IsTy_piV.
    + intros;apply IsTy_piV.
  - change(cval name psi ∈ˢ piV(typeU(Level_eval psi level))(fun A=>piV A(fun _=>piV A(fun _=>typeU 0)))).
    rewrite value;apply EqValues.eqV_mem.
Qed.
End Basis.
End StoredBasisSignatures.
Print Assumptions StoredBasisSignatures.zero.
Print Assumptions StoredBasisSignatures.natural.
Print Assumptions StoredBasisSignatures.equality.
