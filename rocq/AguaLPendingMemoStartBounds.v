(** Array 53 and CTL[56]. The weak invariant only bounds
    stamps, independently of live payloads. The strong invariant
    excludes live slots, including the header alias and all wrapped
    addresses. Clearing the real table restores the strong one. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaMemoLayout AguaLProtectedArray AguaLProtectedControlCell
  AguaLPendingMemoSortHits AguaLPendingMemoSortRows AguaLPendingMemoSortFrame
  AguaCheckerSourceProgram
  AguaLPendingTempMemoTable AguaLPendingMemoSortClear AguaLPendingMemoStartInduction.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaMemoLayout AguaLProtectedArray AguaLProtectedControlCell
  AguaLPendingMemoStartInduction.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingMemoStartBounds.
Local Notation P := AguaCheckerSourceProgram.
Local Notation S := AguaLPendingMemoSortHits.schema.
Definition Bounded := AguaLPendingTempMemoTable.Table (fun _ => True).
Definition Stale m := forall j, U (AguaLPendingMemoSortRows.cell m j 0) < U (memoStamp S m).
Definition allowed name := negb (String.eqb name "check" || String.eqb name "check_b").
Definition modifies name := String.eqb name "ilpl_put" || String.eqb name "ilpl_clear".
Lemma checked : Static allowed modifies.
Proof. vm_compute. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U add mul set64.
Lemma stable : Frame Bounded.
Proof.
  exact (AguaLPendingTempMemoTable.same (fun _ => True)).
Qed.
Lemma retained : Frame Stale.
Proof.
  intros m t [Array Control] Before j.
  assert (Stamp : memoStamp S t = memoStamp S m).
  { unfold memoStamp. exact (f_equal (fun v => add v (W 1)) Control). }
  rewrite Stamp. unfold AguaLPendingMemoSortRows.cell,readWord. rewrite Array. exact (Before j).
Qed.
Lemma weaken m : Stale m -> Bounded m.
Proof.
  intros Old j. split;[exact (Z.lt_le_incl _ _ (Old j))|intros;exact I].
Qed.
Lemma clear k args s vs t :
  invoke P (exec P k) "ilpl_clear" args s = Ok (vs,t) ->
  Bounded (heap s) -> Stale (heap t).
Proof.
  intros Run Good j.
  destruct (AguaLPendingMemoSortClear.clear _ _ _ _ _ Run) as [Same Strict].
  unfold AguaLPendingMemoSortRows.cell,readWord. rewrite Same.
  exact (Z.le_lt_trans _ _ _ (proj1 (Good j)) Strict).
Qed.
Lemma update : Exceptional modifies Bounded.
Proof.
  intros name k args s vs t Writer Run Good.
  unfold modifies in Writer. apply orb_true_iff in Writer as [Put|Clear].
  - apply String.eqb_eq in Put. subst name.
    exact (AguaLPendingTempMemoTable.put (fun _ => True) _ _ _ _ _ Run Good I).
  - apply String.eqb_eq in Clear. subst name.
    exact (weaken _ (clear _ _ _ _ _ Run Good)).
Qed.
Theorem bounded name k args s vs t : allowed name = true ->
  invoke P (exec P k) name args s = Ok (vs,t) ->
  Bounded (heap s) -> Bounded (heap t).
Proof.
  exact (invoke_safe allowed modifies Bounded name k args s vs t checked stable update).
Qed.
End AguaLPendingMemoStartBounds.
