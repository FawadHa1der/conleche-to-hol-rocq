(** Source Array.setIfInBounds and ByteArray.set! preserve lengths and other slots. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ExportRoundsChunkTable.
Import ListNotations.
Unset Implicit Arguments.
Module ExportRoundsSet.
Fixpoint set A(xs:list A)i v:=match xs,i with
 |[],_=>[]|_::rest,0=>v::rest|x::rest,S i=>x::set A rest i v end.
Theorem size A(xs:list A)i v:length(set A xs i v)=length xs.
Proof. revert i;induction xs;intros[|i];cbn[set length];auto. Qed.
Theorem lookup A(xs:list A)i v k:nth_error(set A xs i v)k=
 if k=?i then if i<?length xs then Some v else None else nth_error xs k.
Proof.
 revert i k;induction xs as[|x xs IH];intros i k.
 - cbn[set length];assert(Stop:(i<?0)=false)by(apply Nat.ltb_ge;lia);rewrite Stop;destruct(k=?i);destruct k;reflexivity.
 - destruct i as[|i],k as[|k];cbn[set nth_error length Nat.eqb Nat.ltb];auto.

Qed.
Theorem nth_value A(xs:list A)i v k default:nth k(set A xs i v)default=
 if(k=?i)&&(i<?length xs)then v else nth k xs default.
Proof.
 pose proof(lookup A xs i v k)as Get.
 destruct(k=?i)eqn:Equal;[apply Nat.eqb_eq in Equal;subst k|];cbn[andb]in Get|-*.
 - destruct(i<?length xs)eqn:Inside.
   + apply nth_error_nth with(d:=default)in Get;exact Get.
   + apply Nat.ltb_ge in Inside;rewrite !nth_overflow;try rewrite size;auto.
 - destruct(nth_error xs k)eqn:Old.
   + apply nth_error_nth with(d:=default)in Get;apply nth_error_nth with(d:=default)in Old;congruence.
   + apply nth_error_None in Old;rewrite !nth_overflow;try rewrite size;auto.
Qed.
Theorem byte_set xs i v k:ExportRoundsChunkTable.byteN(set nat xs i v)k=
 if(k=?i)&&(i<?length xs)then v else ExportRoundsChunkTable.byteN xs k.
Proof. apply nth_value. Qed.
End ExportRoundsSet.
Print Assumptions ExportRoundsSet.lookup.
