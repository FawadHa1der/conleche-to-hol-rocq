(** Decode the saved job count, the two pin arguments and the signed
    test in the live memory of the caller. No instruction consumes
    an undefined bit. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes
  X64NumericDecode X64NumericExecution X64ExecutionBound X64MainMoves
  X64OutputExecution X64OutputSteps X64CallerExecution X64CallerBytes.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes
  X64NumericDecode X64NumericExecution X64ExecutionBound X64MainMoves
  X64OutputExecution X64OutputSteps X64CallerExecution X64CallerBytes.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64CallerSelect.

Definition Slot d i v :=
  load 8 (dmem d) (offset (regs d RSP) i) = Some (U v).

Lemma load_slot b p k d bits xs n dst i v :
  (List.length xs <= 15)%nat -> p + Z.of_nat n = k ->
  (forall suffix, numericDecode (site b p) (xs ++ suffix) =
    Some (Mov64 (Reg dst) (RM (Mem (Addr RSP None (Z.of_nat i)))),n)) ->
  Slot d i v -> BytesAt (dmem d) (site b p) xs ->
  Step b p d bits k (setReg d dst v) bits.
Proof.
  intros Width EndAt Decode Read Code.
  refine (regular_step b p k d bits xs _ n _ _ Width EndAt Decode _ Code).
  intro. cbn [interp readOp readRM]. unfold readMem.
  assert (At : addr d (Addr RSP None (Z.of_nat i)) = offset (regs d RSP) i).
  { unfold addr, offset. cbn [base displacement index]. now rewrite Z.add_0_r. }
  unfold Slot in Read. rewrite At, Read, W_U, writeReg64. reflexivity.
Qed.

Definition withPins b d mode :=
  setReg (setReg (setReg d R13 mode) RDX (site b 12400)) RCX (W 1441908).
Definition comparedMode d :=
  setFlags d (cmpFlags32 (lo32 (U (regs d R13))) (lo32 2)).
Definition selectedMode b d mode := comparedMode (withPins b d mode).

Lemma compare_mode b d bits :
  BytesAt (dmem d) (site b 1498888) cmpMode ->
  choose (callerExecute (State d (site b 1498888))) bits =
    Some (State (comparedMode d) (site b 1498892),bits).
Proof.
  intro Code. destruct (current_prefix 15 _ _ _ Code ltac:(cbn [cmpMode List.length]; lia))
    as [suffix Window].
  assert (Old : numericDecode (site b 1498888) (cmpMode ++ suffix) = None) by reflexivity.
  assert (Rejected : decodeExtra (cmpMode ++ suffix) = None) by reflexivity.
  assert (Decode : decodeCompare (cmpMode ++ suffix) = Some (Cmp32 R13 2,4%nat))
    by reflexivity.
  unfold callerExecute, outputExecute. cbn [machine pc].
  rewrite Window, Old, Rejected. cbn [machine pc].
  try rewrite Window. rewrite Decode, (advance b 1498888 4 1498892 eq_refl). reflexivity.
Qed.

Lemma jump_mode b d bits :
  BytesAt (dmem d) (site b 1498892) jlSingle ->
  Step b 1498892 d bits (if test CL (status d) then 1499029 else 1498898) d bits.
Proof.
  intro Code. destruct (current_prefix 15 _ _ _ Code ltac:(cbn [jlSingle List.length]; lia))
    as [suffix Window].
  assert (Target : numericTarget (site b 1498892) (jlSingle ++ suffix) =
    add (offset (site b 1498892) 6) (W 131)) by reflexivity.
  assert (Decode : numericDecode (site b 1498892) (jlSingle ++ suffix) =
    Some (JumpIf CL EmptyString,6%nat)).
  { set (p := site b 1498892).
    change ((if X64Words.eqb (add (offset p 6) (W 131)) (add (offset p 6) (W 131))
      then Some (JumpIf CL EmptyString,6%nat) else None) = Some (JumpIf CL EmptyString,6%nat)).
    now rewrite X64Words.eqb_refl. }
  unfold Step. apply lift_step. unfold numericExecute. cbn [machine pc].
  rewrite Window, Decode, Target, (advance b 1498892 6 1498898 eq_refl),
    (relocate b 1498898 131 1499029 eq_refl).
  cbn [interp]. destruct (test CL (status d)); reflexivity.
Qed.

Lemma prepare_pins b d bits mode :
  SelectAt (dmem d) b -> Slot d 32 mode ->
  drive outputExecute 3 (State d (site b 1498871)) bits =
    Some (State (withPins b d mode) (site b 1498888),bits).
Proof.
  intros Code Read.
  set (m := setReg d R13 mode).
  set (p := setReg m RDX (site b 12400)).
  pose proof (load_slot b 1498871 1498876 d bits readMode 5 R13 32 mode
    ltac:(cbn [readMode List.length]; lia) eq_refl ltac:(intro; reflexivity) Read
    (subbytes _ b 1498871 selectText 0 readMode eq_refl Code)) as First.
  pose proof (lea_step b 1498876 1498883 m bits leaPins RDX (-1486483) 12400
    ltac:(cbn [leaPins List.length]; lia) eq_refl eq_refl
    ltac:(intro; reflexivity) ltac:(intro; reflexivity)
    (subbytes _ b 1498871 selectText 5 leaPins eq_refl Code)) as Second.
  pose proof (extra_step b 1498883 1498888 p bits pinsLength (Imm32 RCX 1441908) 5
    (setReg p RCX (W 1441908)) bits ltac:(cbn [pinsLength List.length]; lia)
    eq_refl ltac:(intro; reflexivity) ltac:(intro; reflexivity) eq_refl
    (subbytes _ b 1498871 selectText 12 pinsLength eq_refl Code)) as Third.
  unfold Step in First,Second,Third.
  cbn [drive]. rewrite First. fold m. rewrite Second. fold p. rewrite Third. reflexivity.
Qed.

Theorem choose_checker b d bits mode :
  SelectAt (dmem d) b -> Slot d 32 mode ->
  drive callerExecute 5 (State d (site b 1498871)) bits =
    Some (State (selectedMode b d mode)
      (site b (if sequential mode then 1499029 else 1498898)),bits).
Proof.
  intros Code Read.
  pose proof (lift_output _ _ _ _ (prepare_pins b d bits mode Code Read)) as First.
  pose proof (compare_mode b (withPins b d mode) bits
    (subbytes _ b 1498871 selectText 17 cmpMode eq_refl Code)) as Compare.
  pose proof (jump_mode b (selectedMode b d mode) bits
    (subbytes _ b 1498871 selectText 21 jlSingle eq_refl Code)) as Jump.
  assert (Test : test CL (status (selectedMode b d mode)) = sequential mode)
    by exact (signed_mode mode).
  unfold Step in Jump. rewrite Test in Jump.
  pose proof (lift_output_step _ _ _ Jump) as Last.
  refine (X64MainMoves.drive_more callerExecute 3 2 _ _ _ _ _ _ First _).
  cbn [drive]. rewrite Compare. fold (selectedMode b d mode). rewrite Last. reflexivity.
Qed.

End X64CallerSelect.
Print Assumptions X64CallerSelect.choose_checker.
