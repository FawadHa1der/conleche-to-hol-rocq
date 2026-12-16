(** The realloc return is copied to R15 and the new capacity to R13
    before the null check. The old pointer is no longer in R15 on error. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes X64NumericDecode
  X64NumericExecution X64ExecutionBound X64MainMoves X64PrintGuard X64OutputExecution
  X64OutputSteps X64OutputDispatch X64OutputPaths X64MainDec32 X64MainMapDecode
  X64MainCloseDecode X64MainReadNop X64MainGrowCode.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes X64NumericDecode
  X64NumericExecution X64ExecutionBound X64MainMoves X64PrintGuard X64OutputExecution
  X64OutputSteps X64OutputDispatch X64OutputPaths X64MainDec32 X64MainMapDecode
  X64MainCloseDecode X64MainReadNop X64MainGrowCode.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainGrowBranch.

Definition resumed d bits := tested (enlarged d) RAX bits.
Local Opaque W U load store readExecute closeExecute mapExecute.

Lemma repeat_step b d bits :
  BytesAt (dmem d) (site b 1498664) useNew ->
  Step b 1498664 d bits (if test CNE (status d) then 1498592 else 1498666) d bits.
Proof.
  intro Code. refine (conditional b 1498664 1498666 1498592 (-74) d bits useNew CNE
    _ eq_refl eq_refl _ _ Code).
  - cbn [useNew List.length]. lia.
  - intro. reflexivity.
  - intro suffix. set (p := site b 1498664).
    change ((if X64Words.eqb (add (offset p 2) (W (-74))) (add (offset p 2) (W (-74)))
      then Some (JumpIf CNE EmptyString,2%nat) else None) =
      Some (JumpIf CNE EmptyString,2%nat)).
    now rewrite X64Words.eqb_refl.
Qed.

Lemma fail_step b d bits :
  BytesAt (dmem d) (site b 1498666) toFailure ->
  Step b 1498666 d bits 1499633 d bits.
Proof.
  intro Code.
  destruct (current_prefix 15 _ _ _ Code ltac:(cbn [toFailure List.length]; lia))
    as [suffix Window].
  set (p := site b 1498666).
  assert (Target : numericTarget p (toFailure ++ suffix) = add (offset p 5) (W 962))
    by reflexivity.
  assert (Decode : numericDecode p (toFailure ++ suffix) = Some (Jump EmptyString,5%nat)).
  { change ((if X64Words.eqb (add (offset p 5) (W 962)) (add (offset p 5) (W 962))
      then Some (Jump EmptyString,5%nat) else None) = Some (Jump EmptyString,5%nat)).
    now rewrite X64Words.eqb_refl. }
  unfold Step. apply lift_step. unfold numericExecute. cbn [machine pc]. rewrite Window.
  fold p. rewrite Decode, Target. unfold p.
  rewrite (advance b 1498666 5 1498671 eq_refl),
    (X64OutputSteps.relocate b 1498671 962 1499633 eq_refl).
  reflexivity.
Qed.

Theorem result_run b d bits :
  GrowAt (dmem d) b ->
  (regs d RAX = W 0 ->
    drive readExecute 5 (State d (site b 1498655)) bits =
      Some (State (resumed d bits) (site b 1499633),skip bits)) /\
  (regs d RAX <> W 0 ->
    drive readExecute 4 (State d (site b 1498655)) bits =
      Some (State (resumed d bits) (site b 1498592),skip bits)).
Proof.
  intro Code.
  set (a := setReg d R15 (regs d RAX)).
  pose proof (move64 b 1498655 1498658 d bits replacePtr R15 RAX eq_refl
    ltac:(intro; reflexivity) (subbytes _ b 1498635 growText 20 replacePtr eq_refl Code)
    ltac:(cbn [replacePtr List.length]; lia)) as Ptr.
  pose proof (move64 b 1498658 1498661 a bits replaceCap R13 R12 eq_refl
    ltac:(intro; reflexivity) (subbytes _ b 1498635 growText 23 replaceCap eq_refl Code)
    ltac:(cbn [replaceCap List.length]; lia)) as Cap.
  pose proof (extra_step b 1498661 1498664 (enlarged d) bits testNew (TestSelf RAX) 3
    (resumed d bits) (skip bits) ltac:(cbn [testNew List.length]; lia)
    eq_refl ltac:(intro; reflexivity) ltac:(intro; reflexivity) eq_refl
    (subbytes _ b 1498635 growText 26 testNew eq_refl Code)) as Test.
  pose proof (repeat_step b (resumed d bits) (skip bits)
    (subbytes _ b 1498635 growText 29 useNew eq_refl Code)) as Branch.
  assert (Zero : U (W 0) = 0) by (rewrite U_W; reflexivity).
  change (test CNE (status (resumed d bits))) with (negb (U (regs d RAX) =? 0)) in Branch.
  split.
  - intro Null. rewrite Null, Zero, Z.eqb_refl in Branch.
    pose proof (fail_step b (resumed d bits) (skip bits)
      (subbytes _ b 1498635 growText 31 toFailure eq_refl Code)) as Jump.
    apply lift_close, lift_map, lift_argv, lift_scalar.
    refine (link _ _ _ _ _ _ _ 4 _ _ Ptr _).
    refine (link _ _ _ _ _ _ _ 3 _ _ Cap _).
    refine (link _ _ _ _ _ _ _ 2 _ _ Test _).
    refine (link _ _ _ _ _ _ _ 1 _ _ Branch _).
    exact (link _ _ _ _ _ _ _ 0 _ _ Jump eq_refl).
  - intro Nonnull.
    assert (Nonzero : U (regs d RAX) <> 0).
    { intro Bad. apply Nonnull, U_injective. rewrite Bad. symmetry. exact Zero. }
    rewrite (proj2 (Z.eqb_neq _ _) Nonzero) in Branch.
    apply lift_close, lift_map, lift_argv, lift_scalar.
    refine (link _ _ _ _ _ _ _ 3 _ _ Ptr _).
    refine (link _ _ _ _ _ _ _ 2 _ _ Cap _).
    refine (link _ _ _ _ _ _ _ 1 _ _ Test _).
    exact (link _ _ _ _ _ _ _ 0 _ _ Branch eq_refl).
Qed.

End X64MainGrowBranch.
Print Assumptions X64MainGrowBranch.result_run.
