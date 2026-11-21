(** Extending a little-endian natural by one carry word has the exact
    radix-weighted value required by the original nat_dec append. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia Ring.
From ConLeche Require Import X64Words AguaLFrontNatMadWords.
Import ListNotations X64Words AguaLFrontNatMadWords.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatLimbAppend.
Local Opaque U W wordModulus.
Theorem limb_value_append xs ys:limbValueZ(xs++ys)=limbValueZ xs+wordModulus^Z.of_nat(List.length xs)*limbValueZ ys.
Proof.
 induction xs as[|x xs IH];cbn[List.app List.length limbValueZ];[change(wordModulus^Z.of_nat 0)with 1;ring|].
 rewrite IH,Nat2Z.inj_succ,Z.pow_succ_r by lia;ring.
Qed.
Theorem limb_value_append_one xs carry:limbValueZ(xs++[carry])=limbValueZ xs+wordModulus^Z.of_nat(List.length xs)*U carry.
Proof. rewrite limb_value_append;cbn[limbValueZ];ring. Qed.
End AguaLFrontNatLimbAppend.
Print Assumptions AguaLFrontNatLimbAppend.limb_value_append_one.
