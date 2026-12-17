(** Protection tests for ordinary statements include both counts,
    the mode and generation, both tiers of each row and slot array,
    and the extra metadata column. The only direct exception is
    reflagging CTL[1] in the promotion wrappers. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLBceLoads AguaLBceState
  AguaLBce AguaLBceFacts AguaLBcePostContract AguaLBcePost
  AguaLArenaSchema AguaLArenaSchemaArrays AguaLArenaMemory AguaLArenaStoreReadFrame
  AguaLProtectedControlCell AguaLProtectedArray AguaLPendingLevelLeaves
  AguaLPendingTempListPiStore AguaLPendingTempListPiTables AguaLPendingTempListPiReflag
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLBceLoads AguaLBceState
  AguaLBceFacts AguaLBcePostContract AguaLBcePost
  AguaLArenaSchema AguaLArenaSchemaArrays AguaLArenaMemory AguaLArenaStoreReadFrame
  AguaLProtectedControlCell AguaLProtectedArray AguaLPendingLevelLeaves
  AguaLPendingTempListPiStore AguaLPendingTempListPiTables.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListPiFrame.
Local Notation P := AguaCheckerSourceProgram.
Definition control j := controlSafeb j (fun _ => false).
Definition array n := arraySafeb n (fun _ => false).
Definition protected w c :=
  control (W 62) c && control (W 1) c &&
  control (add (countAddress (shape w)) (W 0)) c &&
  control (add (countAddress (shape w)) (W 1)) c &&
  array (recordArray (shape w)) c && array (slotArray (shape w)) c && array (AguaLPendingLevelLeaves.column w) c.
Definition plain c := forallb (fun f => protected (spec f) c) families.
Definition flag a i := match i with
  | Const x => Nat.eqb a 1 && X64Words.eqb x (W 1)
  | _ => false
  end.
Local Opaque AguaCheckerSourceProgram W U add set64 exec invoke.
Lemma kept k c s r t w :
  protected w c = true -> step P (exec P k) c s = Ok (r,t) -> Still w (heap s) (heap t).
Proof.
  unfold protected. intros Test Run. rewrite !andb_true_iff in Test.
  destruct Test as [[[[[[Epoch Mode] Low] High] Rows] Slots] Col].
  pose proof (proj2 (post_sizes (@fsound_stepExec P k c s AguaLBce.empty r t Run
    (holds_empty s)))) as Sizes.
  rewrite <- exec_unroll in Run.
  assert (Cell : forall j, control j c = true -> ControlPreserved j s t).
  { intros j Safe. exact (exec_control_preserved j (fun _ => false) P (Datatypes.S k)
      ltac:(intros fn fd Bad;discriminate) c s r t Safe Run). }
  assert (Arr : forall a, array a c = true -> ArrayPreserved a s t).
  { intros a Safe. exact (exec_array_preserved a (fun _ => false) P (Datatypes.S k)
      ltac:(intros fn fd Bad;discriminate) c s r t Safe Run). }
  split.
  - constructor.
    + exact (Sizes _).
    + exact (Cell _ Epoch).
    + exact (Cell _ Mode).
    + intros u Small. destruct (tier_small_cases _ Small) as [->| ->].
      * exact (Cell _ Low).
      * exact (Cell _ High).
    + intro u. split.
      * exact (Arr _ Rows (tierA (recordArray (shape w)) u) eq_refl).
      * exact (Arr _ Slots (tierA (slotArray (shape w)) u) eq_refl).
  - intro u. exact (Arr _ Col (tierA (AguaLPendingLevelLeaves.column w) u) eq_refl).
Qed.
Lemma preserve k c s r t :
  plain c = true -> step P (exec P k) c s = Ok (r,t) ->
  Live (heap s) -> Live (heap t).
Proof.
  intros Test Run Start f. unfold plain in Test. rewrite forallb_forall in Test.
  exact (framed _ _ _ (kept k c s r t (spec f) (Test f (member f)) Run) (Start f)).
Qed.
Lemma store k a i e s r t :
  plain (St64 a i e) || flag a i = true ->
  step P (exec P k) (St64 a i e) s = Ok (r,t) ->
  Live (heap s) -> Live (heap t).
Proof.
  intros Test Run Start. apply orb_true_iff in Test as [Safe|Change].
  - exact (preserve _ _ _ _ _ Safe Run Start).
  - destruct i as [w|x|op l d|z j|z j|z|z|cmp l d|data j|g|z tier j|z tier|src j|z tier j|z tier j hi];
      try discriminate Change.
    cbn [flag] in Change. apply andb_true_iff in Change as [A I].
    apply Nat.eqb_eq in A. apply X64Words.eqb_spec in I. subst a w.
    cbn [step evalE bind] in Run.
    destruct (evalE e s) as [v|error];cbn [bind] in Run;[|discriminate].
    destruct (bound (W 1) (words (heap s) (tier0 1)));[|discriminate].
    injection Run as Signal Last. subst t.
    exact (AguaLPendingTempListPiReflag.preserve v _ Start).
Qed.
End AguaLPendingTempListPiFrame.
Print Assumptions AguaLPendingTempListPiFrame.kept
  AguaLPendingTempListPiFrame.preserve AguaLPendingTempListPiFrame.store.
