(** The actual base-257 byte-string key is injective. The nonzero digit
    range distinguishes empty names and every byte, including zero. *)
From Stdlib Require Import Strings.String Strings.Ascii NArith.NArith micromega.Lia.
From ConLeche Require Import AguaLFunctionTrees.
Import AguaLFunctionTrees.
Set Implicit Arguments.
Module AguaLFunctionNames.
Lemma name_code_cons b s : N.to_nat (nameCode (String b s))=nat_of_ascii b+1+257*N.to_nat (nameCode s).
Proof. cbn [nameCode]; rewrite !N2Nat.inj_add,!N2Nat.inj_mul,Nat2N.id; reflexivity. Qed.
Theorem name_code_injective a b : nameCode a=nameCode b -> a=b.
Proof.
  revert b; induction a as [|x a IH]; intros [|y b] Eq; [reflexivity| | |].
  - apply (f_equal N.to_nat) in Eq; rewrite name_code_cons in Eq; cbn [nameCode N.to_nat] in Eq; lia.
  - apply (f_equal N.to_nat) in Eq; rewrite name_code_cons in Eq; cbn [nameCode N.to_nat] in Eq; lia.
  - apply (f_equal N.to_nat) in Eq; rewrite !name_code_cons in Eq.
    pose proof (nat_ascii_bounded x); pose proof (nat_ascii_bounded y).
    assert (Byte:nat_of_ascii x=nat_of_ascii y) by lia.
    assert (Tail:nameCode a=nameCode b) by (apply N2Nat.inj; lia).
    apply (f_equal ascii_of_nat) in Byte; rewrite !ascii_nat_embedding in Byte.
    subst y; rewrite (IH b Tail); reflexivity.
Qed.
Print Assumptions name_code_injective.
End AguaLFunctionNames.
