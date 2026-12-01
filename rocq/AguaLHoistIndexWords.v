(** Source positions occupy the complete machine-word index range.
    The actual encoded positions retain successor, comparison and address meanings. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaLStackFrames AguaLHoistSourceIndex AguaLHoistNote.
Import X64Words AguaLStackFrames AguaLHoistSourceIndex AguaLHoistNote.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistIndexWords.
Lemma encoded_add position:indexWord position=add(W(Z.of_nat position))(W 1).
Proof.
 unfold indexWord,add;rewrite !U_W;change(W(Z.of_nat(Datatypes.S position))=W(Z.of_nat position mod wordModulus+1)).
 rewrite W_add_mod,Nat2Z.inj_succ;reflexivity.
Qed.
Theorem encoded_address base position:targetAddress base(indexWord position)=add base(W(Z.of_nat position)).
Proof. unfold targetAddress;rewrite encoded_add,<-add_assoc;apply add_sub_restore. Qed.
Theorem encoded_predecessor position:sub(indexWord position)(W 1)=W(Z.of_nat position).
Proof. rewrite encoded_add;apply add_sub_restore. Qed.
Theorem encoded_unsigned size position:
 (position<size)%nat->Z.of_nat size<wordModulus->U(indexWord position)=Z.of_nat(Datatypes.S position).
Proof. intros Inside Size;unfold indexWord;rewrite U_W;apply Z.mod_small;rewrite Nat2Z.inj_succ;lia. Qed.
Theorem encoded_nonzero size position:
 (position<size)%nat->Z.of_nat size<wordModulus->X64Words.eqb(indexWord position)(W 0)=false.
Proof.
 intros Inside Size;apply X64Words.eqb_false;intro Equal;apply(f_equal U)in Equal;rewrite(encoded_unsigned size position Inside Size)in Equal.
 change(Z.of_nat(Datatypes.S position)=0)in Equal;rewrite Nat2Z.inj_succ in Equal;lia.
Qed.
Theorem encoded_equal size left right:
 (left<size)%nat->(right<size)%nat->Z.of_nat size<wordModulus->
 X64Words.eqb(indexWord left)(indexWord right)=Nat.eqb left right.
Proof.
 intros Left Right Size;unfold X64Words.eqb;rewrite(encoded_unsigned size left Left Size),(encoded_unsigned size right Right Size).
 destruct(Nat.eqb left right)eqn:Equal.
 - apply Nat.eqb_eq in Equal;subst right;apply Z.eqb_refl.
 - apply Nat.eqb_neq in Equal;apply Z.eqb_neq;rewrite !Nat2Z.inj_succ;lia.
Qed.
Theorem encoded_less size left right:
 (left<size)%nat->(right<size)%nat->Z.of_nat size<wordModulus->
 (U(indexWord left)<?U(indexWord right))=Nat.ltb left right.
Proof.
 intros Left Right Size;rewrite(encoded_unsigned size left Left Size),(encoded_unsigned size right Right Size).
 destruct(Nat.ltb left right)eqn:Less.
 - apply Nat.ltb_lt in Less;apply Z.ltb_lt;rewrite !Nat2Z.inj_succ;lia.
 - apply Nat.ltb_ge in Less;apply Z.ltb_ge;rewrite !Nat2Z.inj_succ;lia.
Qed.
End AguaLHoistIndexWords.
Print Assumptions AguaLHoistIndexWords.encoded_less.
