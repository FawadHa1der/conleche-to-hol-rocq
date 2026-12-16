(** The conditional route to reached put arguments. In a simultaneous
    graph induction use Argument.Scope directly, feeding Completed only
    for the immediate successful subcall of the sequence head. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLPendingLqPath AguaLPendingWorkerGraphEffects
  AguaLPendingKeyScope AguaLPendingMemoSortHits AguaLPendingMemoSortArgument
  AguaLPendingMemoSortRows AguaLPendingMemoSortFrame AguaLPendingMemoSortFlow
  AguaLPendingMemoSortPath AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLPendingLqPath AguaLPendingWorkerGraphEffects.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingMemoSortValues.
Local Notation P := AguaCheckerSourceProgram.
Module A := AguaLPendingMemoSortArgument.
Module K := AguaLPendingKeyScope.
Module F := AguaLPendingMemoSortFlow.
Local Opaque AguaCheckerSourceProgram W U run exec invoke ld64.

Section Worker.
Variable root : string.
Variable fuel : nat.
Variable actual : list word.
Variable initial : mem.
Local Notation route := (Reach root fuel actual initial).
Definition Results := forall owner k xs es s vs replies t,
  route owner (Datatypes.S k) (Call xs "lv_sub_int" es) s ->
  evalArgs es s = Ok vs -> invoke P (exec P k) "lv_sub_int" vs s = Ok (replies,t) ->
  K.Result "lv_sub_int" replies (heap t).
Hypothesis Returned : Results.
Lemma path owner n c s : route owner n c s -> A.At n c s.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k guard a b s value Path IH Guard|owner k guard a s Path IH Guard
    |owner k guard a s mid Path IH Guard Body
    |owner k outputs f es s values fd Path IH Args Lookup].
  - exact (A.fresh _ _ _ _ Lookup).
  - exact (proj1 IH).
  - apply (proj2 IH mid Prefix). intros xs es Eq values replies u Eval Run _.
    subst a. exact (Returned _ _ _ _ _ _ _ _ (@First _ _ _ _ _ _ _ _ _ Path) Eval Run).
  - pose proof (IH value Guard) as Branch. destruct value;exact Branch.
  - exact (IH k s).
  - destruct k;[exact I|]. exact IH.
  - exact (A.fresh _ _ _ _ Lookup).
Qed.
Theorem values : F.Values root fuel actual initial.
Proof.
  intros owner k outputs es s vs replies t Path Args _.
  exact (path _ _ _ _ Path eq_refl vs Args).
Qed.
Theorem entries :
  F.Growth root fuel actual initial ->
  AguaLPendingMemoSortFrame.ordinaryCall root = true ->
  AguaLPendingMemoSortRows.Table initial ->
  AguaLPendingMemoSortPath.Entries root fuel actual initial.
Proof.
  intros More Root Start. exact (F.entries _ _ _ _ More values Root Start).
Qed.
End Worker.
End AguaLPendingMemoSortValues.
Print Assumptions AguaLPendingMemoSortValues.entries.
