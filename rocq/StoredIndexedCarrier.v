(** The stored list frame and the constructed block frame have the same
    least fixed point on every member, and the same complete carrier frame. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  Family Tuple TupleTower HoleMono HoleFrame IndexedCtor StoredLfpDatum StoredIndexedDatum StoredIndexedFrame.
Import ListNotations.
Unset Implicit Arguments.
Module StoredIndexedCarrier.
Module D:=StoredLfpDatum.
Module T:=TupleTowers.
Module IC:=IndexedConstructors.
Module S:=StoredIndexedDatum.
Section Fibre.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(cval:Name->(Name->nat)->V)(names:list Name)
  (level:(Name->nat)->nat)(indexLevel:nat->(Name->nat)->nat)
  (params:list Expr)(ownParams ids:nat->list Expr)
  (fields results:nat->list(list Expr))(ctorName:nat->nat->Name).
Local Abbreviation datum:=(S.datum C M H env cval names level indexLevel params ownParams ids fields results ctorName).
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Local Abbreviation k:=(length names).
Local Abbreviation u psi:=(fun m=>indexLevel m psi).
Local Abbreviation actualIndices psi rho:=(MemberHoleFrames.indices C M H cval env psi(u psi)ids rho).
Local Abbreviation actualFrame psi rho:=(MemberHoleFrames.frame C M H cval env psi k(u psi)ids rho).
Definition actual psi rho:=IC.carrier C M H cval env psi(level psi)k(u psi)(actualIndices psi rho)(actualFrame psi rho)fields results.
Lemma frame:forall psi rho X,D.frame C M H datum psi rho X=actualFrame psi rho X.
Proof. intros;apply TupleExt;intro i;exact(StoredIndexedFrame.member C M H cval env psi k(u psi)ids rho X i). Qed.
Theorem carrier:forall psi rho m,m<k->D.carrier C M H datum psi rho m=actual psi rho m.
Proof.
  intros psi rho m hm;apply(Tuples.lfpTuple_congr C M H);[intros;reflexivity| |exact hm].
  intros X hx c hc.
  change(IC.operator C M H cval env psi(level psi)(u psi)(actualIndices psi rho)(D.frame C M H datum psi rho)fields results X c=
    IC.operator C M H cval env psi(level psi)(u psi)(actualIndices psi rho)(actualFrame psi rho)fields results X c).
  unfold IC.operator;rewrite frame;reflexivity.
Qed.
Theorem carrier_frame:forall psi rho,
  D.frame C M H datum psi rho(D.carrier C M H datum psi rho)=actualFrame psi rho(actual psi rho).
Proof.
  intros psi rho;rewrite frame;apply TupleExt;intro i;unfold MemberHoleFrames.frame.
  destruct(i <? k)eqn:hi;[apply Nat.ltb_lt in hi|reflexivity].
  unfold MemberHoleFrames.holeVal;rewrite carrier by lia;reflexivity.
Qed.
End Fibre.
End StoredIndexedCarrier.
Print Assumptions StoredIndexedCarrier.carrier_frame.
