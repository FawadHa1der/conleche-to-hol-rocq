(** The malloc result is checked before R15 is updated. Since the
    selected capacity is nonzero, the initial count cannot require a
    realloc. The next instruction really executed is the long NOP. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Proofs X64SetupStoreBytes
  X64ExecutionBound X64MainMoves X64PrintGuard X64ELFMapping X64OutputExecution
  X64OutputSteps X64OutputFrame X64OutputDispatch X64OutputPaths X64MainDec32
  X64MainMapDecode X64MainMapReturn X64MainCloseDecode X64MainReadNop.
Import ListNotations X64Words X64 X64Memory X64Proofs X64SetupStoreBytes
  X64ExecutionBound X64MainMoves X64PrintGuard X64ELFMapping X64OutputExecution
  X64OutputSteps X64OutputFrame X64OutputDispatch X64OutputPaths X64MainDec32
  X64MainMapDecode X64MainMapReturn X64MainCloseDecode X64MainReadNop.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainReadStart.

Definition ptrTest := [B 72; B 133; B 192].
Definition failDisp := [B 46; B 4; B 0; B 0].
Definition resetCount := [B 69; B 49; B 246].
Definition doubleCount := [B 79; B 141; B 36; B 54].
Definition cmpCap := [B 77; B 57; B 238].
Definition toGrowth := [B 116; B 57].
Definition startText := ptrTest ++ (B 15 :: B 132 :: failDisp) ++ saveMapping ++
  resetCount ++ doubleCount ++ cmpCap ++ toGrowth ++ padding.
Definition StartAt m b := BytesAt m (site b 1498554) startText.

Lemma start_loaded f b m :
  ImageAt f b m -> FileAt f 1494458 startText -> StartAt m b.
Proof.
  intros Image Code. refine (to_bytes f b m 1498554 1494458 startText Image Code _).
  intros i Bound. change (i < 38)%nat in Bound. unfold Offsets. lia.
Qed.

Definition empty d (bits : Bits) := narrowResult (withMapping d) R14 0 (bits 0%nat).
Definition doubled d := setReg d R12 (add (regs d R14) (regs d R14)).
Definition compareCap d :=
  setFlags d (subFlags (regs d R14) (regs d R13) (sub (regs d R14) (regs d R13))).
Definition started d bits := compareCap (doubled (empty d bits)).

Local Opaque W U load store closeExecute readExecute.

Lemma pointer_guard b d bits :
  StartAt (dmem d) b ->
  drive closeExecute 2 (State d (site b 1498554)) bits =
    Some (State (tested d RAX bits)
      (site b (if U (regs d RAX) =? 0 then 1499633 else 1498563)),skip bits).
Proof.
  intro Code.
  pose proof (extra_step b 1498554 1498557 d bits ptrTest (TestSelf RAX) 3
    (tested d RAX bits) (skip bits) ltac:(cbn [ptrTest List.length]; lia)
    eq_refl ltac:(intro; reflexivity) ltac:(intro; reflexivity) eq_refl
    (subbytes _ b 1498554 startText 0 ptrTest eq_refl Code)) as Test.
  pose proof (near_step b 1498557 1498563 1499633 1070 (tested d RAX bits) (skip bits)
    (B 132) failDisp CE eq_refl eq_refl eq_refl eq_refl eq_refl
    (subbytes _ b 1498554 startText 3 (B 15 :: B 132 :: failDisp) eq_refl Code)) as Jump.
  refine (follow _ _ _ _ _ _ _ 1 _ _ (known _ _ _ _ _ _ _ Test) _).
  exact (follow _ _ _ _ _ _ _ 0 _ _ (known _ _ _ _ _ _ _ Jump) eq_refl).
Qed.

Lemma double_step b d bits :
  BytesAt (dmem d) (site b 1498569) doubleCount ->
  Step b 1498569 d bits 1498573 (doubled d) bits.
Proof.
  intro Code. refine (regular_step b 1498569 1498573 d bits doubleCount
    (Lea R12 (Addr R14 (Some (R14,Sc1)) 0)) 4 _ _ _ eq_refl _ _ Code).
  - cbn [doubleCount List.length]. lia.
  - intro. reflexivity.
  - intro. cbn [interp]. unfold addr. cbn [base displacement index scaleZ].
    rewrite Z.add_0_r, Z.mul_1_l. reflexivity.
Qed.

Lemma compare_step b d bits :
  BytesAt (dmem d) (site b 1498573) cmpCap ->
  Step b 1498573 d bits 1498576 (compareCap d) bits.
Proof.
  intro Code. refine (regular_step b 1498573 1498576 d bits cmpCap
    (Cmp (Reg R14) (RM (Reg R13))) 3 _ _ _ eq_refl _ _ Code).
  - cbn [cmpCap List.length]. lia.
  - intro. reflexivity.
  - intro. cbn [interp readOp]. rewrite !readReg64. reflexivity.
Qed.

Lemma growth_step b d bits :
  BytesAt (dmem d) (site b 1498576) toGrowth ->
  Step b 1498576 d bits (if test CE (status d) then 1498635 else 1498578) d bits.
Proof.
  intro Code. refine (conditional b 1498576 1498578 1498635 57 d bits toGrowth CE
    _ eq_refl eq_refl _ _ Code).
  - cbn [toGrowth List.length]. lia.
  - intro. reflexivity.
  - intro suffix. set (p := site b 1498576).
    change ((if X64Words.eqb (add (offset p 2) (W 57)) (add (offset p 2) (W 57))
      then Some (JumpIf CE EmptyString,2%nat) else None) =
      Some (JumpIf CE EmptyString,2%nat)).
    now rewrite X64Words.eqb_refl.
Qed.

Lemma prepare_run b d bits :
  StartAt (dmem d) b -> 1 <= U (regs d R13) ->
  drive closeExecute 5 (State d (site b 1498563)) bits =
    Some (State (started d bits) (site b 1498578),skip bits).
Proof.
  intros Code Cap.
  pose proof (move64 b 1498563 1498566 d bits saveMapping R15 RAX eq_refl
    ltac:(intro; reflexivity) (subbytes _ b 1498554 startText 9 saveMapping eq_refl Code)
    ltac:(cbn [saveMapping List.length]; lia)) as Save.
  pose proof (scalar_step b 1498566 1498569 (withMapping d) bits resetCount
    (ScalarExtra (Zero32 R14)) 3 (empty d bits) (skip bits)
    ltac:(cbn [resetCount List.length]; lia) eq_refl
    ltac:(intro; unfold Fresh; repeat split; reflexivity) ltac:(intro; reflexivity) eq_refl
    (subbytes _ b 1498554 startText 12 resetCount eq_refl Code)) as Zero.
  assert (Init : Hit b 1498566 (withMapping d) bits 1498569 (empty d bits) (skip bits)).
  { apply lift_map_step. exact Zero. }
  pose proof (double_step b (empty d bits) (skip bits)
    (subbytes _ b 1498554 startText 15 doubleCount eq_refl Code)) as Scale.
  pose proof (compare_step b (doubled (empty d bits)) (skip bits)
    (subbytes _ b 1498554 startText 19 cmpCap eq_refl Code)) as Compare.
  pose proof (growth_step b (started d bits) (skip bits)
    (subbytes _ b 1498554 startText 22 toGrowth eq_refl Code)) as Branch.
  assert (Miss : test CE (status (started d bits)) = false).
  { transitivity (X64Words.eqb (W 0) (regs d R13)).
    - exact (cmp_equal (W 0) (regs d R13)).
    - unfold X64Words.eqb. rewrite U_W. change ((0 =? U (regs d R13)) = false).
      apply Z.eqb_neq. lia. }
  rewrite Miss in Branch.
  refine (follow _ _ _ _ _ _ _ 4 _ _ (known _ _ _ _ _ _ _ Save) _).
  refine (follow _ _ _ _ _ _ _ 3 _ _ Init _).
  refine (follow _ _ _ _ _ _ _ 2 _ _ (known _ _ _ _ _ _ _ Scale) _).
  refine (follow _ _ _ _ _ _ _ 1 _ _ (known _ _ _ _ _ _ _ Compare) _).
  exact (follow _ _ _ _ _ _ _ 0 _ _ (known _ _ _ _ _ _ _ Branch) eq_refl).
Qed.

Theorem enter_read b d bits :
  StartAt (dmem d) b -> 1 <= U (regs d R13) ->
  drive readExecute 6 (State d (site b 1498563)) bits =
    Some (State (started d bits) (site b 1498592),skip bits).
Proof.
  intros Code Cap.
  exact (X64MainMoves.drive_more readExecute 5 1 _ _ _ _ _ _
    (lift_close _ _ _ _ (prepare_run b d bits Code Cap))
    (nop_step b (started d bits) (skip bits)
      (subbytes _ b 1498554 startText 24 padding eq_refl Code))).
Qed.

End X64MainReadStart.
Print Assumptions X64MainReadStart.pointer_guard X64MainReadStart.enter_read.
