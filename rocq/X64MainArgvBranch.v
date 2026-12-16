(** The two successors of strncmp. The integer result is tested in EAX,
    so all upper halves of RAX give the same decision. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CallHoare X64SetupStoreBytes
  X64NumericDecode X64ExecutionBound X64MainMoves X64PrintGuard X64ELFMapping
  X64OutputExecution X64OutputSteps X64OutputFrame X64OutputPaths X64MainTest32.
Import ListNotations X64Words X64 X64Memory X64CallHoare X64SetupStoreBytes
  X64NumericDecode X64ExecutionBound X64MainMoves X64PrintGuard X64ELFMapping
  X64OutputExecution X64OutputSteps X64OutputFrame X64OutputPaths X64MainTest32.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainArgvBranch.

Definition resetJobs := [B 49; B 219].
Definition testResult := [B 133; B 192].
Definition jumpDifferent := [B 117; B 36].
Definition skipPrefix := [B 73; B 131; B 199; B 7].
Definition passDigits := [B 76; B 137; B 255].
Definition nullEnd := [B 49; B 246].
Definition decimalBase := [B 186; B 10; B 0; B 0; B 0].
Definition parseDisp := [B 112; B 81; B 17; B 0].
Definition optionText := resetJobs ++ testResult ++ jumpDifferent ++ skipPrefix ++
  passDigits ++ nullEnd ++ decimalBase ++ (B 232 :: parseDisp).
Definition OptionAt m b := BytesAt m (site b 1498311) optionText.

Lemma option_size : Z.of_nat (List.length optionText) = 25.
Proof. reflexivity. Qed.

Lemma option_loaded f b m :
  ImageAt f b m -> FileAt f 1494215 optionText -> OptionAt m b.
Proof.
  intros Image Code. refine (to_bytes f b m 1498311 1494215 optionText Image Code _).
  intros i Bound. pose proof option_size. unfold Offsets. lia.
Qed.

Definition clearedJobs d (bits : Bits) := narrowResult d RBX 0 (bits 0%nat).
Definition decided d bits := tested32 (clearedJobs d bits) RAX (skip bits 0%nat).
Definition different d := negb (low d RAX =? 0).

Local Opaque W U.

Lemma jump_step b d bits :
  BytesAt (dmem d) (site b 1498315) jumpDifferent ->
  Step b 1498315 d bits (if test CNE (status d) then 1498353 else 1498317) d bits.
Proof.
  intro Code. refine (conditional b 1498315 1498317 1498353 36 d bits jumpDifferent CNE
    _ eq_refl eq_refl _ _ Code).
  - cbn [jumpDifferent List.length]. lia.
  - intro. reflexivity.
  - intro suffix. set (p := site b 1498315).
    change ((if X64Words.eqb (add (offset p 2) (W 36)) (add (offset p 2) (W 36))
      then Some (JumpIf CNE EmptyString,2%nat) else None) =
      Some (JumpIf CNE EmptyString,2%nat)).
    now rewrite X64Words.eqb_refl.
Qed.

Theorem result_branch b d bits :
  OptionAt (dmem d) b ->
  drive testExecute 3 (State d (site b 1498311)) bits =
    Some (State (decided d bits)
      (site b (if different d then 1498353 else 1498317)),skip (skip bits)).
Proof.
  intro Code.
  pose proof (extra_step b 1498311 1498313 d bits resetJobs (Zero32 RBX) 2
    (clearedJobs d bits) (skip bits) ltac:(cbn [resetJobs List.length]; lia)
    eq_refl ltac:(intro; reflexivity) ltac:(intro; reflexivity) eq_refl
    (subbytes _ b 1498311 optionText 0 resetJobs eq_refl Code)) as Clear.
  pose proof (test32_step b 1498313 1498315 (clearedJobs d bits) (skip bits)
    (B 192) RAX eq_refl ltac:(intro; reflexivity)
    (subbytes _ b 1498311 optionText 2 testResult eq_refl Code)) as Check.
  pose proof (jump_step b (decided d bits) (skip (skip bits))
    (subbytes _ b 1498311 optionText 4 jumpDifferent eq_refl Code)) as Jump.
  assert (Take : test CNE (status (decided d bits)) = different d) by reflexivity.
  rewrite Take in Jump.
  exact (X64MainMoves.drive_more testExecute 1 2 _ _ _ _ _ _
    (single _ _ _ _ _ _ _ Clear)
    (X64MainMoves.drive_more testExecute 1 1 _ _ _ _ _ _ Check
      (single _ _ _ _ _ _ _ Jump))).
Qed.

Definition digits d :=
  let x := W 7 in let y := regs d R15 in let v := add x y in
  setReg (setFlags d (addFlags x y v)) R15 v.

Definition parseArgs d (bits : Bits) :=
  let p := digits d in
  let q := setReg p RDI (regs p R15) in
  setReg (narrowResult q RSI 0 (bits 0%nat)) RDX (W 10).

Definition parseCall b d bits := callState (parseArgs d bits) (site b 1498336).

Lemma digits_step b d bits :
  BytesAt (dmem d) (site b 1498317) skipPrefix ->
  Step b 1498317 d bits 1498321 (digits d) bits.
Proof.
  intro Code.
  refine (regular_step b 1498317 1498321 d bits skipPrefix (Bin Add (Reg R15) (Imm 7))
    4 _ _ _ eq_refl _ _ Code).
  - cbn [skipPrefix List.length]. lia.
  - intro. reflexivity.
  - intro. cbn [interp readOp]. rewrite readReg64, writeReg64. reflexivity.
Qed.

Lemma digits_address d : regs (digits d) R15 = offset (regs d R15) 7.
Proof.
  change (add (W 7) (regs d R15) = offset (regs d R15) 7).
  unfold add, offset. rewrite U_W, Z.add_comm. reflexivity.
Qed.

Theorem parse_request b d bits :
  OptionAt (dmem d) b -> (exists v, load 8 (dmem d) (callSP d) = Some v) ->
  drive testExecute 5 (State d (site b 1498317)) bits =
    Some (State (parseCall b d bits) (site b 2633296),skip bits).
Proof.
  intros Code Space.
  set (p := digits d).
  set (q := setReg p RDI (regs p R15)).
  set (z := narrowResult q RSI 0 (bits 0%nat)).
  pose proof (digits_step b d bits
    (subbytes _ b 1498311 optionText 6 skipPrefix eq_refl Code)) as AddPtr.
  pose proof (move64 b 1498321 1498324 p bits passDigits RDI R15 eq_refl
    ltac:(intro; reflexivity) (subbytes _ b 1498311 optionText 10 passDigits eq_refl Code)
    ltac:(cbn [passDigits List.length]; lia)) as Pass.
  pose proof (extra_step b 1498324 1498326 q bits nullEnd (Zero32 RSI) 2 z (skip bits)
    ltac:(cbn [nullEnd List.length]; lia) eq_refl ltac:(intro; reflexivity)
    ltac:(intro; reflexivity) eq_refl
    (subbytes _ b 1498311 optionText 13 nullEnd eq_refl Code)) as Null.
  pose proof (extra_step b 1498326 1498331 z (skip bits) decimalBase (Imm32 RDX 10) 5
    (parseArgs d bits) (skip bits) ltac:(cbn [decimalBase List.length]; lia)
    eq_refl ltac:(intro; reflexivity) ltac:(intro; reflexivity) eq_refl
    (subbytes _ b 1498311 optionText 15 decimalBase eq_refl Code)) as Base.
  pose proof (direct_call b 1498331 1498336 2633296 1134960 (parseArgs d bits)
    (skip bits) parseDisp eq_refl eq_refl eq_refl eq_refl Space
    (subbytes _ b 1498311 optionText 20 (B 232 :: parseDisp) eq_refl Code)) as Call.
  apply lift_basic.
  refine (link _ _ _ _ _ _ _ 4 _ _ AddPtr _).
  refine (link _ _ _ _ _ _ _ 3 _ _ Pass _).
  refine (link _ _ _ _ _ _ _ 2 _ _ Null _).
  refine (link _ _ _ _ _ _ _ 1 _ _ Base _).
  exact (link _ _ _ _ _ _ _ 0 _ _ Call eq_refl).
Qed.

End X64MainArgvBranch.
Print Assumptions X64MainArgvBranch.result_branch X64MainArgvBranch.parse_request.
