(** The first five instructions of print_verdict, from the live stack
    PUSH through the JE that selects the "accept" path. The two logical
    operations consume arbitrary AF bits. Neither bit changes the path. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership
  X64SetupStoreBytes X64NumericDecode X64NumericExecution X64ExecutionBound
  X64DecodeRM X64DecodeChecker X64ELFMainCall X64MainMoves X64MainTail
  AguaLGenLea AguaLPhysicalLayout AguaLPhysicalMemory AguaLStackFrames.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership
  X64SetupStoreBytes X64NumericDecode X64NumericExecution X64ExecutionBound
  X64DecodeRM X64DecodeChecker X64ELFMainCall X64MainMoves X64MainTail
  AguaLGenLea AguaLPhysicalLayout AguaLPhysicalMemory AguaLStackFrames.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64PrintGuard.

Definition acceptWord := W 71757147230292.
Definition saveRax := [B 80].
Definition acceptImm := [B 72; B 184; B 84; B 80; B 69; B 67; B 67; B 65; B 0; B 0].
Definition xorFirst := [B 72; B 49; B 248].
Definition orSecond := [B 72; B 9; B 240].
Definition ifZero := [B 116; B 36].
Definition guard := saveRax ++ acceptImm ++ xorFirst ++ orSecond ++ ifZero.

Definition saved d :=
  let sp := sub (regs d RSP) (W 8) in
  setReg (setMem d (store 8 (dmem d) sp (U (regs d RAX)))) RSP sp.

Definition entryWindow gap := continuation ++ gap ++ guard.

Lemma window_size gap : Z.of_nat (List.length gap) = 731 ->
  Z.of_nat (List.length (entryWindow gap)) = 778.
Proof.
  intro Size. unfold entryWindow. rewrite !List.app_length, !Nat2Z.inj_add, Size.
  reflexivity.
Qed.

Lemma split_window bias m gap :
  Z.of_nat (List.length gap) = 731 ->
  BytesAt m (returnPC bias) (entryWindow gap) ->
  BytesAt m (returnPC bias) continuation /\ BytesAt m (printPC bias) guard.
Proof.
  intros Size Window. unfold entryWindow in Window.
  destruct (bytes_split _ _ _ _ Window) as [First Rest].
  destruct (bytes_split _ _ _ _ Rest) as [_ Last].
  split; [exact First|].
  assert (At : offset (offset (returnPC bias) (List.length continuation)) (List.length gap) =
    printPC bias).
  { rewrite offset_add. unfold offset, returnPC, printPC.
    rewrite U_W, W_add_mod, Nat2Z.inj_add, Size. apply (f_equal W).
    change (1499049 + bias + (28+731) = 1499808 + bias). lia. }
  now rewrite At in Last.
Qed.

Lemma saved_step p d bits :
  BytesAt (dmem d) p saveRax ->
  (exists v, load 8 (dmem d) (sub (regs d RSP) (W 8)) = Some v) ->
  choose (numericExecute (State d p)) bits = Some (State (saved d) (offset p 1),bits).
Proof.
  intros Code [v Old]. destruct (current_prefix 15 _ _ _ Code ltac:(cbn [saveRax List.length]; lia))
    as [tail Window].
  assert (Decode : numericDecode p (saveRax ++ tail) = Some (Push (RM (Reg RAX)),1%nat))
    by reflexivity.
  unfold numericExecute. cbn [machine pc]. rewrite Window, Decode.
  cbn [interp readOp]. rewrite readReg64. unfold writeMem. rewrite Old. reflexivity.
Qed.

Lemma immediate_step p d bits :
  BytesAt (dmem d) p acceptImm ->
  choose (numericExecute (State d p)) bits =
    Some (State (setReg d RAX acceptWord) (offset p 10),bits).
Proof.
  intro Code. destruct (current_prefix 15 _ _ _ Code ltac:(cbn [acceptImm List.length]; lia))
    as [tail Window].
  assert (Decode : numericDecode p (acceptImm ++ tail) =
    Some (Mov64 (Reg RAX) (Imm 71757147230292),10%nat)) by reflexivity.
  unfold numericExecute. cbn [machine pc]. rewrite Window, Decode.
  cbn [interp readOp]. rewrite writeReg64. reflexivity.
Qed.

Definition xorWord x y := W (Z.lxor (U x) (U y)).
Definition orWord x y := W (Z.lor (U x) (U y)).
Definition logic d v af := setReg (setFlags d (fromResult v false af false)) RAX v.
Definition skip (bits : Bits) : Bits := fun i => bits (Datatypes.S i).

Lemma xor_step p d (bits : Bits) :
  BytesAt (dmem d) p xorFirst ->
  choose (numericExecute (State d p)) bits =
    Some (State (logic d (xorWord (regs d RAX) (regs d RDI)) (bits 0%nat))
      (offset p 3),skip bits).
Proof.
  intro Code. destruct (current_prefix 15 _ _ _ Code ltac:(cbn [xorFirst List.length]; lia))
    as [tail Window].
  assert (Decode : numericDecode p (xorFirst ++ tail) =
    Some (Bin Xor (Reg RAX) (RM (Reg RDI)),3%nat)) by reflexivity.
  unfold numericExecute. cbn [machine pc]. rewrite Window, Decode.
  cbn [interp]. rewrite readReg64. cbn [readOp]. rewrite readReg64.
  cbn [choose]. rewrite writeReg64. reflexivity.
Qed.

Lemma or_step p d (bits : Bits) :
  BytesAt (dmem d) p orSecond ->
  choose (numericExecute (State d p)) bits =
    Some (State (logic d (orWord (regs d RAX) (regs d RSI)) (bits 0%nat))
      (offset p 3),skip bits).
Proof.
  intro Code. destruct (current_prefix 15 _ _ _ Code ltac:(cbn [orSecond List.length]; lia))
    as [tail Window].
  assert (Decode : numericDecode p (orSecond ++ tail) =
    Some (Bin Or (Reg RAX) (RM (Reg RSI)),3%nat)) by reflexivity.
  unfold numericExecute. cbn [machine pc]. rewrite Window, Decode.
  cbn [interp]. rewrite readReg64. cbn [readOp]. rewrite readReg64.
  cbn [choose]. rewrite writeReg64. reflexivity.
Qed.

Lemma branch_step p d bits :
  BytesAt (dmem d) p ifZero ->
  choose (numericExecute (State d p)) bits =
    Some (State d (if zf (status d) then add (offset p 2) (W 36) else offset p 2),bits).
Proof.
  intro Code. destruct (current_prefix 15 _ _ _ Code ltac:(cbn [ifZero List.length]; lia))
    as [tail Window].
  assert (Target : numericTarget p (ifZero ++ tail) = add (offset p 2) (W 36)) by reflexivity.
  assert (Decode : numericDecode p (ifZero ++ tail) = Some (JumpIf CE EmptyString,2%nat)).
  { change ((if X64Words.eqb (add (offset p 2) (W 36)) (add (offset p 2) (W 36))
      then Some (JumpIf CE EmptyString,2%nat) else None) = Some (JumpIf CE EmptyString,2%nat)).
    now rewrite X64Words.eqb_refl. }
  unfold numericExecute. cbn [machine pc]. rewrite Window, Decode, Target.
  cbn [interp test]. destruct (zf (status d)); reflexivity.
Qed.

Lemma shifted x : Z.shiftr (U x) 64 = 0.
Proof.
  rewrite Z.shiftr_div_pow2 by lia. apply Z.div_small. exact (U_range x).
Qed.

Lemma word_fit z : Z.shiftr z 64 = 0 -> U (W z) = z.
Proof.
  rewrite Z.shiftr_div_pow2 by lia.
  change (z / wordModulus = 0 -> U (W z) = z).
  intro Hi. rewrite U_W, Z.mod_eq by (unfold wordModulus; lia).
  rewrite Hi. ring.
Qed.

Lemma xor_exact x y : U (xorWord x y) = Z.lxor (U x) (U y).
Proof. apply word_fit. now rewrite Z.shiftr_lxor, !shifted, Z.lxor_nilpotent. Qed.

Lemma or_exact x y : U (orWord x y) = Z.lor (U x) (U y).
Proof. apply word_fit. now rewrite Z.shiftr_lor, !shifted, Z.lor_0_l. Qed.

Definition accepted x y :=
  (X64Words.eqb y (W 0) && X64Words.eqb x acceptWord)%bool.

Lemma guard_equal x y :
  Z.eqb (U (orWord (xorWord acceptWord x) y)) 0 = accepted x y.
Proof.
  unfold accepted. apply Bool.eq_true_iff_eq.
  rewrite Z.eqb_eq, or_exact, xor_exact, Z.lor_eq_0_iff, Z.lxor_eq_0_iff,
    Bool.andb_true_iff, !X64Words.eqb_spec.
  split.
  - intros [A B]. split; apply U_injective; [exact B|now symmetry].
  - intros [-> ->]. split; reflexivity.
Qed.

Lemma saved_address sp d :
  regs d RSP = address (sp+384) -> sub (regs d RSP) (W 8) = address (sp+376).
Proof.
  intro Stack. rewrite Stack.
  replace (address (sp+384)) with (add (address (sp+376)) (W 8)).
  - apply add_sub_restore.
  - unfold address. rewrite W_add_W. apply (f_equal W). lia.
Qed.

Lemma guard_loaded bias sp d :
  0 <= bias -> 2642696 + bias <= Z.of_nat sp ->
  Z.of_nat (sp+384) < wordModulus ->
  regs d RSP = address (sp+384) ->
  BytesAt (dmem d) (printPC bias) guard ->
  BytesAt (dmem (saved d)) (printPC bias) guard.
Proof.
  intros Low Image Top Stack Code i b At.
  assert (Bound : (i < List.length guard)%nat).
  { apply nth_error_Some. rewrite At. discriminate. }
  change (i < 19)%nat in Bound.
  unfold saved. cbn [dmem setReg setMem]. rewrite (saved_address sp d Stack).
  rewrite store_word_frame; [exact (Code _ _ At)|].
  intros j J Eq. rewrite address_offset in Eq. apply (f_equal U) in Eq.
  rewrite address_value in Eq by lia. unfold offset, printPC in Eq.
  rewrite (U_W (1499808 + bias)), W_add_mod in Eq.
  rewrite U_W, Z.mod_small in Eq by lia. lia.
Qed.

Definition destination bias x y :=
  if accepted x y then W (1499863 + bias) else W (1499827 + bias).

Lemma guard_pc bias :
  offset (printPC bias) 19 = W (1499827 + bias) /\
  add (offset (printPC bias) 19) (W 36) = W (1499863 + bias).
Proof.
  unfold offset, printPC. rewrite U_W, W_add_mod, W_add_W. split; apply (f_equal W);
    change (Z.of_nat 19) with 19; lia.
Qed.

(** A change of register leaves memory untouched. Keep the store,
    instruction offsets and 64-bit arithmetic abstract while composing
    the five steps. *)
Local Opaque W U sub add store offset numericExecute choose.

Theorem print_guard bias sp d bits :
  0 <= bias -> 2642696 + bias <= Z.of_nat sp ->
  Z.of_nat (sp+384) < wordModulus ->
  regs d RSP = address (sp+384) ->
  Saves (dmem d) sp -> BytesAt (dmem d) (printPC bias) guard ->
  exists out, drive numericExecute 5 (State d (printPC bias)) bits =
    Some (State out (destination bias (regs d RDI) (regs d RSI)),skip (skip bits)) /\
    regs out RDI = regs d RDI /\ regs out RSI = regs d RSI /\
    regs out RSP = address (sp+376).
Proof.
  intros Low Image Top Stack Save Code.
  assert (Read : exists v, load 8 (dmem d) (sub (regs d RSP) (W 8)) = Some v).
  { rewrite (saved_address sp d Stack). apply load_owned. intros i I. rewrite address_offset.
    apply Save. lia. }
  pose proof (guard_loaded bias sp d Low Image Top Stack Code) as Loaded.
  unfold guard in Code,Loaded.
  destruct (bytes_split _ _ _ _ Code) as [Push _].
  destruct (bytes_split _ _ _ _ Loaded) as [_ Rest].
  destruct (bytes_split _ _ _ _ Rest) as [Immediate Rest1].
  destruct (bytes_split _ _ _ _ Rest1) as [First Rest2].
  destruct (bytes_split _ _ _ _ Rest2) as [Second Branch].
  cbn [saveRax acceptImm xorFirst orSecond List.length] in Immediate, First, Second, Branch.
  set (a := setReg (saved d) RAX acceptWord).
  set (x := logic a (xorWord (regs a RAX) (regs a RDI)) (bits 0%nat)).
  set (y := logic x (orWord (regs x RAX) (regs x RSI)) (skip bits 0%nat)).
  pose proof (saved_step _ d bits Push Read) as Start.
  pose proof (immediate_step _ (saved d) bits Immediate) as Const.
  (* The code is already split into the five concrete instructions.
     State the memory projection at each step before specializing it,
     so conversion never traverses the preceding arithmetic or store. *)
  change (BytesAt (dmem a) (offset (offset (printPC bias) 1) 10) xorFirst) in First.
  change (BytesAt (dmem x) (offset (offset (offset (printPC bias) 1) 10) 3) orSecond) in Second.
  change (BytesAt (dmem y) (offset (offset (offset (offset (printPC bias) 1) 10) 3) 3) ifZero) in Branch.
  pose proof (xor_step _ a bits First) as Mix.
  pose proof (or_step _ x (skip bits) Second) as Compare.
  pose proof (branch_step _ y (skip (skip bits)) Branch) as Last.
  assert (Flag : zf (status y) = accepted (regs d RDI) (regs d RSI)).
  { exact (guard_equal (regs d RDI) (regs d RSI)). }
  rewrite Flag, !offset_add in Last.
  change (choose (numericExecute (State y (offset (printPC bias) 17))) (skip (skip bits)) =
    Some (State y (if accepted (regs d RDI) (regs d RSI)
      then add (offset (printPC bias) 19) (W 36) else offset (printPC bias) 19),skip (skip bits))) in Last.
  rewrite (proj2 (guard_pc bias)), (proj1 (guard_pc bias)) in Last.
  exists y. split.
  - cbn [drive]. rewrite Start, Const. fold a. rewrite Mix. fold x. rewrite Compare. fold y.
    rewrite !offset_add. cbn [Nat.add]. rewrite Last. reflexivity.
  - split; [reflexivity|]. split; [reflexivity|exact (saved_address sp d Stack)].
Qed.

Local Transparent W U sub add store offset numericExecute choose.
Theorem selects_accept bias x y :
  destination bias x y = W (1499863 + bias) <-> y = W 0 /\ x = acceptWord.
Proof.
  assert (Distinct : W (1499827 + bias) <> W (1499863 + bias)).
  { intro Same. apply (f_equal U) in Same. rewrite !U_W in Same.
    assert (Div : (1499863+bias-(1499827+bias)) mod wordModulus = 0).
    { rewrite Zminus_mod, Same, Z.sub_diag. reflexivity. }
    replace (1499863+bias-(1499827+bias)) with 36 in Div by lia. discriminate. }
  unfold destination.
  assert (Spec : accepted x y = true <-> y = W 0 /\ x = acceptWord).
  { unfold accepted. rewrite Bool.andb_true_iff, !X64Words.eqb_spec. reflexivity. }
  rewrite <- Spec. destruct (accepted x y).
  - split; intros; reflexivity.
  - split; intro H; [contradiction|discriminate].
Qed.

End X64PrintGuard.
Print Assumptions
  X64PrintGuard.print_guard
  X64PrintGuard.selects_accept.
