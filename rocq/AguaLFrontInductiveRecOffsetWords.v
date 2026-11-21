(** Small original recursor field offsets embed injectively in machine words. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words.
Import X64Words.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecOffsetWords.
Local Opaque U W.
Theorem rec_offset_word index:(index<11)%nat->U(W(Z.of_nat index))=Z.of_nat index.
Proof. intro Bound;rewrite U_W,Z.mod_small;unfold wordModulus;lia. Qed.
Theorem rec_offsets_different first second:(first<11)%nat->(second<11)%nat->first<>second->W(Z.of_nat first)<>W(Z.of_nat second).
Proof.
 intros First Second Different Equal;apply(f_equal U)in Equal;rewrite !rec_offset_word in Equal by assumption;apply Different,Nat2Z.inj;exact Equal.
Qed.
End AguaLFrontInductiveRecOffsetWords.
Print Assumptions AguaLFrontInductiveRecOffsetWords.rec_offsets_different.
