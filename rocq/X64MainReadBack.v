(** A positive read recomputes twice the new count, compares the
    count with capacity, then either jumps to read or goes to growth. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Proofs X64SetupStoreBytes
  X64NumericDecode X64NumericExecution X64ExecutionBound X64MainMoves X64ELFMapping
  X64OutputExecution X64OutputSteps X64OutputFrame X64MainReadStart
  X64MainCloseDecode X64MainMapDecode X64MainDec32.
Import ListNotations X64Words X64 X64Memory X64Proofs X64SetupStoreBytes
  X64NumericDecode X64NumericExecution X64ExecutionBound X64MainMoves X64ELFMapping
  X64OutputExecution X64OutputSteps X64OutputFrame X64MainReadStart
  X64MainCloseDecode X64MainMapDecode X64MainDec32.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainReadBack.

Definition toRead := [B 117; B 160].
Definition toRealloc := [B 235; B 201].
Definition backText := doubleCount ++ cmpCap ++ toRead ++ toRealloc.
Definition BackAt m b := BytesAt m (site b 1498679) backText.
Definition checked d := compareCap (doubled d).

Lemma back_loaded f b m :
  ImageAt f b m -> FileAt f 1494583 backText -> BackAt m b.
Proof.
  intros Image Code. refine (to_bytes f b m 1498679 1494583 backText Image Code _).
  intros i Bound. change (i < 11)%nat in Bound. unfold Offsets. lia.
Qed.

Local Opaque W U closeExecute.

Lemma double_step b d bits :
  BytesAt (dmem d) (site b 1498679) doubleCount ->
  Step b 1498679 d bits 1498683 (doubled d) bits.
Proof.
  intro Code. refine (regular_step b 1498679 1498683 d bits doubleCount
    (Lea R12 (Addr R14 (Some (R14,Sc1)) 0)) 4 _ _ _ eq_refl _ _ Code).
  - cbn [doubleCount List.length]. lia.
  - intro. reflexivity.
  - intro. cbn [interp]. unfold addr. cbn [base displacement index scaleZ].
    rewrite Z.add_0_r, Z.mul_1_l. reflexivity.
Qed.

Lemma compare_step b d bits :
  BytesAt (dmem d) (site b 1498683) cmpCap ->
  Step b 1498683 d bits 1498686 (compareCap d) bits.
Proof.
  intro Code. refine (regular_step b 1498683 1498686 d bits cmpCap
    (Cmp (Reg R14) (RM (Reg R13))) 3 _ _ _ eq_refl _ _ Code).
  - cbn [cmpCap List.length]. lia.
  - intro. reflexivity.
  - intro. cbn [interp readOp]. rewrite !readReg64. reflexivity.
Qed.

Lemma back_step b d bits :
  BytesAt (dmem d) (site b 1498686) toRead ->
  Step b 1498686 d bits (if test CNE (status d) then 1498592 else 1498688) d bits.
Proof.
  intro Code. refine (conditional b 1498686 1498688 1498592 (-96) d bits toRead CNE
    _ eq_refl eq_refl _ _ Code).
  - cbn [toRead List.length]. lia.
  - intro. reflexivity.
  - intro suffix. set (p := site b 1498686).
    change ((if X64Words.eqb (add (offset p 2) (W (-96))) (add (offset p 2) (W (-96)))
      then Some (JumpIf CNE EmptyString,2%nat) else None) =
      Some (JumpIf CNE EmptyString,2%nat)).
    now rewrite X64Words.eqb_refl.
Qed.

Lemma full_step b d bits :
  BytesAt (dmem d) (site b 1498688) toRealloc ->
  Step b 1498688 d bits 1498635 d bits.
Proof.
  intro Code.
  destruct (current_prefix 15 _ _ _ Code ltac:(cbn [toRealloc List.length]; lia))
    as [suffix Window].
  set (p := site b 1498688).
  assert (Target : numericTarget p (toRealloc ++ suffix) = add (offset p 2) (W (-55)))
    by reflexivity.
  assert (Decode : numericDecode p (toRealloc ++ suffix) = Some (Jump EmptyString,2%nat)).
  { change ((if X64Words.eqb (add (offset p 2) (W (-55))) (add (offset p 2) (W (-55)))
      then Some (Jump EmptyString,2%nat) else None) = Some (Jump EmptyString,2%nat)).
    now rewrite X64Words.eqb_refl. }
  unfold Step. apply lift_step. unfold numericExecute. cbn [machine pc]. rewrite Window.
  fold p. rewrite Decode, Target. unfold p.
  rewrite (advance b 1498688 2 1498690 eq_refl),
    (X64OutputSteps.relocate b 1498690 (-55) 1498635 eq_refl).
  reflexivity.
Qed.

Theorem back_run b d bits :
  BackAt (dmem d) b ->
  (regs d R14 <> regs d R13 ->
    drive closeExecute 3 (State d (site b 1498679)) bits =
      Some (State (checked d) (site b 1498592),bits)) /\
  (regs d R14 = regs d R13 ->
    drive closeExecute 4 (State d (site b 1498679)) bits =
      Some (State (checked d) (site b 1498635),bits)).
Proof.
  intro Code.
  pose proof (double_step b d bits
    (subbytes _ b 1498679 backText 0 doubleCount eq_refl Code)) as Scale.
  pose proof (compare_step b (doubled d) bits
    (subbytes _ b 1498679 backText 4 cmpCap eq_refl Code)) as Compare.
  pose proof (back_step b (checked d) bits
    (subbytes _ b 1498679 backText 7 toRead eq_refl Code)) as Branch.
  assert (Test : test CNE (status (checked d)) =
    negb (X64Words.eqb (regs d R14) (regs d R13)))
    by exact (cmp_not_equal (regs d R14) (regs d R13)).
  rewrite Test in Branch. split.
  - intro Gap. rewrite (proj2 (X64Words.eqb_false _ _) Gap) in Branch.
    apply lift_map, lift_argv, lift_scalar.
    refine (link _ _ _ _ _ _ _ 2 _ _ Scale _).
    refine (link _ _ _ _ _ _ _ 1 _ _ Compare _).
    exact (link _ _ _ _ _ _ _ 0 _ _ Branch eq_refl).
  - intro Full. rewrite (proj2 (X64Words.eqb_spec _ _) Full) in Branch.
    pose proof (full_step b (checked d) bits
      (subbytes _ b 1498679 backText 9 toRealloc eq_refl Code)) as Jump.
    apply lift_map, lift_argv, lift_scalar.
    refine (link _ _ _ _ _ _ _ 3 _ _ Scale _).
    refine (link _ _ _ _ _ _ _ 2 _ _ Compare _).
    refine (link _ _ _ _ _ _ _ 1 _ _ Branch _).
    exact (link _ _ _ _ _ _ _ 0 _ _ Jump eq_refl).
Qed.

End X64MainReadBack.
Print Assumptions X64MainReadBack.back_run.
