(** Ordered writes compose at adjacent offsets, including the original
    source blocks whose base pointer is advanced by a fixed word offset. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLPinVectorWrites.
Import ListNotations X64Words AguaL AguaLPinVectorWrites.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPinVectorCompose.
Theorem address_add base offset:
 address base offset=add base(W(Z.of_nat offset)).
Proof. destruct offset;[cbn[address];rewrite add_zero;reflexivity|reflexivity]. Qed.
Theorem natural_add left right:
 add(W(Z.of_nat left))(W(Z.of_nat right))=W(Z.of_nat(left+right)).
Proof.
 unfold add;rewrite !U_W,W_add_mod.
 rewrite Z.add_comm,W_add_mod,Z.add_comm,Nat2Z.inj_add;reflexivity.
Qed.
Theorem address_shift base shift offset:
 address(add base(W(Z.of_nat shift)))offset=address base(shift+offset).
Proof. rewrite !address_add,add_assoc,natural_add;reflexivity. Qed.
Theorem shifted base shift offset values before after:
 Writes(add base(W(Z.of_nat shift)))offset values before after->
 Writes base(shift+offset)values before after.
Proof.
 intro Run;induction Run as[offset m|offset value values before after Bound Tail IH].
 - apply done.
 - rewrite address_shift in Bound,IH.
   eapply put;[exact Bound|].
   replace(Datatypes.S(shift+offset))with(shift+Datatypes.S offset)%nat by lia.
   exact IH.
Qed.
Theorem append base offset first before middle last after:
 Writes base offset first before middle->
 Writes base(offset+List.length first)last middle after->
 Writes base offset(first++last)before after.
Proof.
 intro First;revert last after.
 induction First as[offset m|offset value values before middle Bound Tail IH];intros last after Last.
 - cbn[List.length]in Last;rewrite Nat.add_0_r in Last;exact Last.
 - cbn;apply put;[exact Bound|apply IH].
   replace(Datatypes.S offset+List.length values)%nat with(offset+List.length(value::values))%nat by(cbn;lia).
   exact Last.
Qed.
End AguaLPinVectorCompose.
Print Assumptions AguaLPinVectorCompose.shifted.
Print Assumptions AguaLPinVectorCompose.append.
