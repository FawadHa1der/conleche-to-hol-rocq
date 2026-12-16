(** Inline advise_huge range selection. The incoming RBX holds s+2*huge-1
    and R13 holds s+ca_slot. The branch and arguments below are derived
    solely from their machine words. No madvise semantics is assumed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Proofs X64CallHoare
  X64SetupStoreBytes X64NumericDecode X64NumericExecution X64ExecutionBound
  X64MainMoves X64ELFMapping X64OutputExecution X64OutputSteps X64OutputFrame
  X64PrintGuard X64OutputPaths X64CallerExecution.
Import ListNotations X64Words X64 X64Memory X64Proofs X64CallHoare
  X64SetupStoreBytes X64NumericDecode X64NumericExecution X64ExecutionBound
  X64MainMoves X64ELFMapping X64OutputExecution X64OutputSteps X64OutputFrame
  X64PrintGuard X64OutputPaths X64CallerExecution.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainAdvise.

Definition moveLo := [B 72; B 137; B 223].
Definition maskLo := [B 72; B 129; B 231; B 0; B 0; B 224; B 255].
Definition moveHi := [B 76; B 137; B 238].
Definition maskHi := [B 72; B 129; B 230; B 0; B 0; B 224; B 255].
Definition endBack := [B 72; B 129; B 198; B 0; B 0; B 224; B 255].
Definition distance := [B 72; B 41; B 254].
Definition emptySpan := [B 118; B 213].
Definition advice := [B 186; B 14; B 0; B 0; B 0].
Definition adviseDisp := [B 235; B 79; B 17; B 0].
Definition resume := [B 235; B 201].
Definition hintText := moveLo ++ maskLo ++ moveHi ++ maskHi ++ endBack ++ distance ++
  emptySpan ++ advice ++ (B 232 :: adviseDisp) ++ resume.
Definition HintAt m b := BytesAt m (site b 1498827) hintText.

Lemma hint_size : Z.of_nat (List.length hintText) = 44.
Proof. reflexivity. Qed.

Lemma hint_loaded f b m :
  ImageAt f b m -> FileAt f 1494731 hintText -> HintAt m b.
Proof.
  intros Image Code. refine (to_bytes f b m 1498827 1494731 hintText Image Code _).
  intros i Bound. pose proof hint_size. unfold Offsets. lia.
Qed.

Definition page x := W (Z.land (U x) (U (W (-2097152)))).
Definition lo d := page (regs d RBX).
Definition hi d := add (W (-2097152)) (page (regs d R13)).
Definition span d := sub (hi d) (lo d).
Definition maskReg d r (bits : Bits) :=
  let v := page (regs d r) in
  setReg (setFlags d (fromResult v false (bits 0%nat) false)) r v.
Definition retreat d :=
  let x := regs d RSI in let k := W (-2097152) in let v := add k x in
  setReg (setFlags d (addFlags k x v)) RSI v.
Definition difference d :=
  let x := regs d RSI in let y := regs d RDI in let v := sub x y in
  setReg (setFlags d (subFlags x y v)) RSI v.
Definition rangeData d bits :=
  let a := maskReg (setReg d RDI (regs d RBX)) RDI bits in
  let b := maskReg (setReg a RSI (regs d R13)) RSI (skip bits) in
  difference (retreat b).
Definition hintArgs d bits := setReg (rangeData d bits) RDX (W 14).

Local Opaque W U add sub.

Lemma mask_step b a k d bits xs r :
  (List.length xs <= 15)%nat -> a + 7 = k ->
  (forall suffix, numericDecode (site b a) (xs ++ suffix) =
    Some (Bin And (Reg r) (Imm (-2097152)),7%nat)) ->
  BytesAt (dmem d) (site b a) xs ->
  Step b a d bits k (maskReg d r bits) (skip bits).
Proof.
  intros Width Next Decode Code.
  refine (regular_step b a k d bits xs _ 7 _ _ Width Next Decode _ Code).
  intro. cbn [interp]. rewrite readReg64. cbn [readOp choose]. rewrite writeReg64.
  reflexivity.
Qed.

Lemma retreat_step b d bits :
  BytesAt (dmem d) (site b 1498847) endBack ->
  Step b 1498847 d bits 1498854 (retreat d) bits.
Proof.
  intro Code. refine (regular_step b 1498847 1498854 d bits endBack
    (Bin Add (Reg RSI) (Imm (-2097152))) 7 _ _ _ eq_refl _ _ Code).
  - cbn [endBack List.length]. lia.
  - intro. reflexivity.
  - intro. cbn [interp readOp]. rewrite readReg64, writeReg64. reflexivity.
Qed.

Lemma distance_step b d bits :
  BytesAt (dmem d) (site b 1498854) distance ->
  Step b 1498854 d bits 1498857 (difference d) bits.
Proof.
  intro Code. refine (regular_step b 1498854 1498857 d bits distance
    (Bin Sub (Reg RSI) (RM (Reg RDI))) 3 _ _ _ eq_refl _ _ Code).
  - cbn [distance List.length]. lia.
  - intro. reflexivity.
  - intro. cbn [interp readOp]. rewrite !readReg64, writeReg64. reflexivity.
Qed.

Lemma span_step b d bits :
  BytesAt (dmem d) (site b 1498857) emptySpan ->
  Step b 1498857 d bits (if test CBE (status d) then 1498816 else 1498859) d bits.
Proof.
  intro Code. refine (conditional b 1498857 1498859 1498816 (-43) d bits emptySpan CBE
    _ eq_refl eq_refl _ _ Code).
  - cbn [emptySpan List.length]. lia.
  - intro. reflexivity.
  - intro suffix. set (p := site b 1498857).
    change ((if X64Words.eqb (add (offset p 2) (W (-43))) (add (offset p 2) (W (-43)))
      then Some (JumpIf CBE EmptyString,2%nat) else None) = Some (JumpIf CBE EmptyString,2%nat)).
    now rewrite X64Words.eqb_refl.
Qed.

Lemma range_condition d bits :
  test CBE (status (rangeData d bits)) = (U (hi d) <=? U (lo d)).
Proof.
  change (test CBE (subFlags (hi d) (lo d) (sub (hi d) (lo d))) = (U (hi d) <=? U (lo d))).
  cbn [test]. rewrite sub_carry_unsigned, sub_zero_equal.
  apply Bool.eq_true_iff_eq. rewrite Bool.orb_true_iff, Z.ltb_lt, Z.eqb_eq, Z.leb_le. lia.
Qed.

(** Each of the AND instructions consumes one undefined auxiliary flag.
    The final SUB overwrites both flags before JBE. *)
Theorem range_branch b d bits :
  HintAt (dmem d) b ->
  drive outputExecute 7 (State d (site b 1498827)) bits =
    Some (State (rangeData d bits) (site b
      (if U (hi d) <=? U (lo d) then 1498816 else 1498859)),skip (skip bits)).
Proof.
  intro Code.
  set (a := setReg d RDI (regs d RBX)).
  set (q := maskReg a RDI bits).
  set (v := setReg q RSI (regs q R13)).
  set (r := maskReg v RSI (skip bits)).
  pose proof (move64 b 1498827 1498830 d bits moveLo RDI RBX eq_refl
    ltac:(intro; reflexivity) (subbytes _ b 1498827 hintText 0 moveLo eq_refl Code)
    ltac:(cbn [moveLo List.length]; lia)) as A.
  pose proof (mask_step b 1498830 1498837 a bits maskLo RDI
    ltac:(cbn [maskLo List.length]; lia) eq_refl ltac:(intro; reflexivity)
    (subbytes _ b 1498827 hintText 3 maskLo eq_refl Code)) as B1.
  pose proof (move64 b 1498837 1498840 q (skip bits) moveHi RSI R13 eq_refl
    ltac:(intro; reflexivity) (subbytes _ b 1498827 hintText 10 moveHi eq_refl Code)
    ltac:(cbn [moveHi List.length]; lia)) as C.
  pose proof (mask_step b 1498840 1498847 v (skip bits) maskHi RSI
    ltac:(cbn [maskHi List.length]; lia) eq_refl ltac:(intro; reflexivity)
    (subbytes _ b 1498827 hintText 13 maskHi eq_refl Code)) as D.
  pose proof (retreat_step b r (skip (skip bits))
    (subbytes _ b 1498827 hintText 20 endBack eq_refl Code)) as E.
  pose proof (distance_step b (retreat r) (skip (skip bits))
    (subbytes _ b 1498827 hintText 27 distance eq_refl Code)) as F.
  pose proof (span_step b (rangeData d bits) (skip (skip bits))
    (subbytes _ b 1498827 hintText 30 emptySpan eq_refl Code)) as G.
  rewrite range_condition in G.
  refine (link _ _ _ _ _ _ _ 6 _ _ A _).
  refine (link _ _ _ _ _ _ _ 5 _ _ B1 _).
  refine (link _ _ _ _ _ _ _ 4 _ _ C _).
  refine (link _ _ _ _ _ _ _ 3 _ _ D _).
  refine (link _ _ _ _ _ _ _ 2 _ _ E _).
  refine (link _ _ _ _ _ _ _ 1 _ _ F _).
  exact (link _ _ _ _ _ _ _ 0 _ _ G eq_refl).
Qed.

Theorem positive_request b d bits :
  HintAt (dmem d) b -> U (lo d) < U (hi d) ->
  (exists v, load 8 (dmem d) (callSP d) = Some v) ->
  let out := callState (hintArgs d bits) (site b 1498869) in
  drive callerExecute 9 (State d (site b 1498827)) bits =
    Some (State out (site b 2633440),skip (skip bits)) /\
  regs out RDI = lo d /\ regs out RSI = span d /\ regs out RDX = W 14 /\
  regs out RSP = callSP d /\
  load 8 (dmem out) (regs out RSP) = Some (U (site b 1498869)).
Proof.
  intros Code Positive Slot out. split.
  - pose proof (range_branch b d bits Code) as Branch.
    rewrite (proj2 (Z.leb_gt _ _) Positive) in Branch.
    pose proof (extra_step b 1498859 1498864 (rangeData d bits) (skip (skip bits)) advice
      (Imm32 RDX 14) 5 (hintArgs d bits) (skip (skip bits))
      ltac:(cbn [advice List.length]; lia) eq_refl ltac:(intro; reflexivity)
      ltac:(intro; reflexivity) eq_refl
      (subbytes _ b 1498827 hintText 32 advice eq_refl Code)) as Arg.
    pose proof (direct_call b 1498864 1498869 2633440 1134571 (hintArgs d bits)
      (skip (skip bits)) adviseDisp eq_refl eq_refl eq_refl eq_refl Slot
      (subbytes _ b 1498827 hintText 37 (B 232 :: adviseDisp) eq_refl Code)) as Call.
    apply lift_output. refine (X64MainMoves.drive_more _ 7 2 _ _ _ _ _ _ Branch _).
    refine (link _ _ _ _ _ _ _ 1 _ _ Arg _).
    exact (link _ _ _ _ _ _ _ 0 _ _ Call eq_refl).
  - split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|apply call_return_word].
Qed.

(** A separate jump from the return PC, with arbitrary post-call data. *)
Lemma resume_step b d bits :
  HintAt (dmem d) b ->
  drive callerExecute 1 (State d (site b 1498869)) bits =
    Some (State d (site b 1498816),bits).
Proof.
  intro Code. apply lift_output.
  pose proof (subbytes _ b 1498827 hintText 42 resume eq_refl Code) as Bytes.
  change (BytesAt (dmem d) (site b 1498869) resume) in Bytes.
  destruct (current_prefix 15 _ _ _ Bytes ltac:(cbn [resume List.length]; lia))
    as [suffix Window].
  set (p := site b 1498869).
  assert (Target : numericTarget p (resume ++ suffix) = add (offset p 2) (W (-55)))
    by reflexivity.
  assert (Decode : numericDecode p (resume ++ suffix) = Some (Jump EmptyString,2%nat)).
  { change ((if X64Words.eqb (add (offset p 2) (W (-55))) (add (offset p 2) (W (-55)))
      then Some (Jump EmptyString,2%nat) else None) = Some (Jump EmptyString,2%nat)).
    now rewrite X64Words.eqb_refl. }
  assert (One : Step b 1498869 d bits 1498816 d bits).
  { unfold Step. apply lift_step. unfold numericExecute. cbn [machine pc]. rewrite Window.
    fold p. rewrite Decode, Target. unfold p.
    rewrite (advance b 1498869 2 1498871 eq_refl),
      (X64OutputSteps.relocate b 1498871 (-55) 1498816 eq_refl).
    reflexivity. }
  exact (link _ _ _ _ _ _ _ 0 _ _ One eq_refl).
Qed.

End X64MainAdvise.
Print Assumptions X64MainAdvise.range_branch X64MainAdvise.positive_request X64MainAdvise.resume_step.
