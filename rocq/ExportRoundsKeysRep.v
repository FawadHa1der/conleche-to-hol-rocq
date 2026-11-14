(** The source Keys.Rep invariant and exact dense/sparse index observations. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsKeys ExportRoundsKeysFind.
Import ListNotations ExportRoundsKeys.
Unset Implicit Arguments.
Module ExportRoundsKeysRep.
Definition Shape keys values:=
 (ids keys=[]/\forall k,k<length values->nth k values 0=first keys+k)\/
 (ids keys<>[]/\ids keys=values).
Definition Rep keys values:=count keys=length values/\Shape keys values.
Theorem key_of keys values k:Shape keys values->k<length values->keyOf keys k=nth k values 0.
Proof.
 intros[[Empty Dense]|[Nonempty Sparse]]Inside;unfold keyOf.
 - rewrite Empty,Dense by assumption;reflexivity.
 - rewrite Sparse;destruct values;[contradiction|reflexivity].
Qed.
Theorem idx_at keys values k:Rep keys values->ExportRoundsKeysFind.Strict values->k<length values->
 idx keys(nth k values 0)=Some k.
Proof.
 intros[Count Shape]Strict Inside;destruct Shape as[[Empty Dense]|[Nonempty Sparse]].
 - unfold idx;rewrite Empty,Dense by exact Inside.
   assert(Low:(first keys<=?first keys+k)=true)by(apply Nat.leb_le;lia).
   assert(High:(first keys+k<?first keys+count keys)=true)by(apply Nat.ltb_lt;lia).
   rewrite Low,High;cbn[andb];f_equal;lia.
 - unfold idx;rewrite Sparse;destruct values as[|x xs];[cbn in Inside;lia|].
   rewrite(ExportRoundsKeysFind.found(x::xs)k Strict Inside),Nat.eqb_refl.
   assert(Bound:(k<?count keys)=true)by(apply Nat.ltb_lt;lia);rewrite Bound;reflexivity.
Qed.
Theorem idx_sound keys value k:idx keys value=Some k->k<count keys/\keyOf keys k=value.
Proof.
 unfold idx,keyOf;destruct(ids keys)as[|x xs]eqn:Ids.
 - destruct((first keys<=?value)&&(value<?first keys+count keys))eqn:Inside;[|discriminate].
   apply Bool.andb_true_iff in Inside as[Low High];apply Nat.leb_le in Low;apply Nat.ltb_lt in High.
   intro Equal;inversion Equal;split;lia.
 - destruct((keysFind(x::xs)value 0(length(x::xs))<?count keys)&&
    (nth(keysFind(x::xs)value 0(length(x::xs)))(x::xs)0=?value))eqn:Inside;[|discriminate].
   apply Bool.andb_true_iff in Inside as[Bound Value];apply Nat.ltb_lt in Bound;apply Nat.eqb_eq in Value.
   intro Equal;inversion Equal;auto.
Qed.
Theorem idx_iff keys values value k:Rep keys values->ExportRoundsKeysFind.Strict values->
 (idx keys value=Some k<->k<length values/\nth k values 0=value).
Proof.
 intros Rep Strict;split.
 - intro Found;pose proof(idx_sound keys value k Found)as[Bound Value];destruct Rep as[Count Shape].
   split;[lia|rewrite<-(key_of keys values k Shape ltac:(lia));exact Value].
 - intros[Bound<-];apply idx_at;assumption.
Qed.
End ExportRoundsKeysRep.
Print Assumptions ExportRoundsKeysRep.idx_iff.
