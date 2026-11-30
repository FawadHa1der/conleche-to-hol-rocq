(** Exact acceptance predicate for the original zero-equivalence call. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Syntax LevelCompare X64Words AguaLLevelZeroSemantics.
Import ListNotations X64Words AguaLLevelZeroSemantics.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLLevelEquivZeroContract.
Definition LevelEquivZeroReply returned value:=exists reply,returned=[reply]/\(reply=W 2<->UniverseCompare.isEquiv value Syntax.LZero=Some true).
Lemma simplified_nonzero_not_zero value:
 Syntax.Level_simplify value<>Syntax.LZero->~LevelZero(Syntax.Level_simplify value).
Proof.
 intros Nonzero Zero;apply Nonzero;apply(proj1(level_zero_characterization value));apply(proj1(level_zero_simplified value));exact Zero.
Qed.
Lemma simplified_nonzero_not_equiv value:
 Syntax.Level_simplify value<>Syntax.LZero->UniverseCompare.isEquiv value Syntax.LZero<>Some true.
Proof. intros Nonzero Equiv;apply Nonzero;exact(proj1(UniverseCompare.isEquiv_zero_iff value)Equiv). Qed.
End AguaLLevelEquivZeroContract.
Print Assumptions AguaLLevelEquivZeroContract.simplified_nonzero_not_zero.
