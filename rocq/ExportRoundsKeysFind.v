(** Lower-bound search finds exactly the sparse chunk's matching key. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Arith.Compare_dec Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsKeys.
Import ListNotations ExportRoundsKeys.
Unset Implicit Arguments.
Module ExportRoundsKeysFind.
Definition Ordered ids:=forall a b,a<=b->b<length ids->nth a ids 0<=nth b ids 0.
Definition Choice ids j lo hi k:=lo<=k<=hi/\
 (forall i,lo<=i<k->nth i ids 0<j)/\(forall i,k<=i<hi->j<=nth i ids 0).
Lemma fuel fuel:forall ids j lo hi,Ordered ids->lo<=hi->hi<=length ids->hi-lo<=fuel->
 Choice ids j lo hi(findFuel fuel ids j lo hi).
Proof.
 induction fuel as[|fuel IH];intros ids j lo hi Order Range Bound Enough.
 - cbn[findFuel];unfold Choice;split;[lia|split;intros i I;lia].
 - cbn[findFuel];destruct(lo<?hi)eqn:Advance.
   2:{apply Nat.ltb_ge in Advance;unfold Choice;split;[lia|split;intros i I;lia]. }
   apply Nat.ltb_lt in Advance;pose proof(midpoint lo hi Advance)as Middle.
   set(mid:=(lo+hi)/2)in *;destruct(nth mid ids 0<?j)eqn:Below.
   + apply Nat.ltb_lt in Below.
     destruct(IH ids j(S mid)hi Order ltac:(lia)Bound ltac:(lia))as[Answer[Left Right]].
     unfold Choice;split;[lia|split;[|exact Right]].
     intros i I;destruct(le_lt_dec i mid).
     * pose proof(Order i mid l ltac:(lia));lia.
     * apply Left;lia.
   + apply Nat.ltb_ge in Below.
     destruct(IH ids j lo mid Order ltac:(lia)ltac:(lia)ltac:(lia))as[Answer[Left Right]].
     unfold Choice;split;[lia|split;[exact Left|]].
     intros i I;destruct(lt_dec i mid).
     * apply Right;lia.
     * pose proof(Order mid i ltac:(lia)ltac:(lia));lia.
Qed.
Theorem correct ids j lo hi:Ordered ids->lo<=hi->hi<=length ids->Choice ids j lo hi(keysFind ids j lo hi).
Proof. intros;apply fuel;auto. Qed.
Definition Strict ids:=forall a b,a<b->b<length ids->nth a ids 0<nth b ids 0.
Lemma strict_ordered ids:Strict ids->Ordered ids.
Proof. intros Strict a b Before Bound;destruct(Nat.eq_dec a b);[subst;lia|pose proof(Strict a b ltac:(lia)Bound);lia]. Qed.
Theorem found ids i:Strict ids->i<length ids->keysFind ids(nth i ids 0)0(length ids)=i.
Proof.
 intros Strict Inside;pose proof(correct ids(nth i ids 0)0(length ids)(strict_ordered ids Strict)ltac:(lia)ltac:(lia))as[Bound[Left Right]].
 set(k:=keysFind ids(nth i ids 0)0(length ids))in *.
 destruct(lt_eq_lt_dec k i)as[[Before|Equal]|After];[|exact Equal|].
 - pose proof(Right k ltac:(lia));pose proof(Strict k i Before Inside);lia.
 - pose proof(Left i ltac:(lia));lia.
Qed.
End ExportRoundsKeysFind.
Print Assumptions ExportRoundsKeysFind.correct.
Print Assumptions ExportRoundsKeysFind.found.
