(** The non-declining path from ca_start to the first call in checker.s,
    lines 21813-21824. The input is X64DeclineBytes.imageBytes, the same
    140-byte PIE slice at virtual address 0x198f36. The call at offset 50
    has displacement -174603 from offset 55, reaching ca_start_a0 at
    virtual address 0x16e562. Fetch uses current data memory, including
    after the driver stores. We stop at the callee entry.

    Image loading, symbol provenance and the relation of the scalar
    interpreter to hardware remain external. No callee behavior is assumed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool
  Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64Abi X64DeclineBytes X64DeclineUnified.
Import ListNotations X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64Abi X64DeclineBytes X64DeclineUnified.
Open Scope string_scope.
Open Scope Z_scope.
Set Implicit Arguments.
Module X64DriverEntryBytes.

Definition allocation : Z := 6253472382976.
Definition phaseA b := W (b + 1500514).
Definition driverLabels b name :=
  if String.eqb name "ca_start_a0" then phaseA b else imageLabels b name.

(** Extend only the missing encodings in the first driver block. The
    displacement check prevents translating an arbitrary rel32 into the
    symbolic call used by the scalar interpreter. *)
Inductive entryOp :=
| LocalOp : decoded -> entryOp
| RelativeCall : Z -> entryOp.

Definition decodeEntry (xs : list Z) : option entryOp :=
  match decodeSmall xs with
  | Some op => Some (LocalOp op)
  | None =>
    match xs with
    | 76 :: 1 :: 192 :: _ =>
      Some (LocalOp (Plain (Bin Add (Reg RAX) (RM (Reg R8))) 3))
    | 76 :: 137 :: 56 :: _ =>
      Some (LocalOp (Plain (Mov64 (Mem (Addr RAX None 0)) (RM (Reg R15))) 3))
    | 65 :: 91 :: _ => Some (LocalOp (Plain (Pop (Reg R11)) 2))
    | 76 :: 137 :: 88 :: disp :: _ =>
      if byteValid disp then
        Some (LocalOp (Plain
          (Mov64 (Mem (Addr RAX None (signExtend8 disp))) (RM (Reg R11))) 4))
      else None
    | 77 :: 137 :: 199 :: _ =>
      Some (LocalOp (Plain (Mov64 (Reg R15) (RM (Reg R8))) 3))
    | 73 :: 185 :: imm =>
      match readImmediate 8 imm with
      | Some z => Some (LocalOp (Plain (Mov64 (Reg R9) (Imm z)) 10))
      | None => None
      end
    | 232 :: disp =>
      match readImmediate 4 disp with
      | Some z => Some (RelativeCall (signExtend32 z))
      | None => None
      end
    | _ => None
    end
  end.

Definition resolveEntry b (i : nat) op :=
  match op with
  | LocalOp d => resolveDecoded b i d
  | RelativeCall delta =>
    let target := W (b + startVirtual + Z.of_nat (i + 5) + delta) in
    if eqb target (phaseA b)
    then Some (Call "ca_start_a0", imagePC b (i + 5))
    else None
  end.

Definition entryFetch b (m : memory) (position : word) :=
  let delta := U position - (b + startVirtual) in
  if (0 <=? delta) && (delta <? 140) then
    let i := Z.to_nat delta in
    match memoryBytes b m i (fetchWidth i) with
    | Some window =>
      match decodeEntry window with
      | Some op => resolveEntry b i op
      | None => None
      end
    | None => None
    end
  else None.

Lemma fetch_window b m i :
  ImageFits b -> CodeImage b m -> (i < 140)%nat ->
  entryFetch b m (imagePC b i) =
  match decodeEntry (imageWindow i (fetchWidth i)) with
  | Some op => resolveEntry b i op | None => None end.
Proof.
  intros Fits Loaded Bound. unfold entryFetch.
  rewrite image_pc_unsigned by (try exact Fits; lia).
  replace (b + startVirtual + Z.of_nat i - (b + startVirtual))
    with (Z.of_nat i) by lia.
  rewrite Nat2Z.id.
  assert (Lower : (0 <=? Z.of_nat i) = true) by (apply Z.leb_le; lia).
  assert (Upper : (Z.of_nat i <? 140) = true) by (apply Z.ltb_lt; lia).
  rewrite Lower, Upper. cbn [andb].
  rewrite memory_bytes_loaded by (try exact Loaded; apply fetch_width_bound; exact Bound).
  reflexivity.
Qed.

Lemma fetch_guard_branch b m : ImageFits b -> CodeImage b m ->
  entryFetch b m (imagePC b 13) =
    Some (JumpIf CB "ca_drv_decline", imagePC b 15).
Proof.
  intros Fits Loaded. rewrite fetch_window by (try assumption; lia).
  unfold decodeEntry. rewrite window_branch, decode_branch.
  pose proof (@fetch_branch b Fits) as Old.
  cbn [fetch imageExecutable] in Old.
  rewrite fetch_at, decode_branch in Old by (try exact Fits; lia).
  exact Old.
Qed.

Lemma decode_first_call : decodeEntry (imageWindow 50 (fetchWidth 50)) =
  Some (RelativeCall (-174603)).
Proof. vm_compute; reflexivity. Qed.
Lemma truncated_call : decodeEntry [232; 245; 85; 253] = None.
Proof. vm_compute; reflexivity. Qed.
Lemma wrong_call_target : resolveEntry 0 50 (RelativeCall (-174602)) = None.
Proof. vm_compute; reflexivity. Qed.

Lemma fetch_first_call b m : ImageFits b -> CodeImage b m ->
  entryFetch b m (imagePC b 50) = Some (Call "ca_start_a0", imagePC b 55).
Proof.
  intros Fits Loaded. rewrite fetch_window, decode_first_call by (try assumption; lia).
  change ((if eqb (W (b + 1675062 + 55 + (-174603))) (W (b + 1500514))
    then Some (Call "ca_start_a0", imagePC b 55) else None) =
    Some (Call "ca_start_a0", imagePC b 55)).
  replace (b + 1675062 + 55 + (-174603)) with (b + 1500514) by lia.
  now rewrite eqb_refl.
Qed.

(** Execute exactly n existing X64.execute steps. The executable is rebuilt
    from each successive memory, so the code frame must survive each store. *)
Fixpoint steps b (n : nat) (Q : state -> Prop) (s : state) : Prop :=
  match n with
  | O => Q s
  | Datatypes.S k =>
    All (steps b k Q)
      (execute (Executable (driverLabels b) (entryFetch b (dmem (machine s)))) s)
  end.

Lemma instruction_step b n Q d i op next :
  entryFetch b (dmem d) (imagePC b i) = Some (op, next) ->
  All (steps b n Q) (interp (driverLabels b) next op d
    (fun t => Done (State t next)) (fun a t => Done (State t a))) ->
  steps b (Datatypes.S n) Q (State d (imagePC b i)).
Proof.
  intros Fetch Next. cbn [steps]. unfold execute. cbn [fetch machine pc].
  rewrite Fetch. exact Next.
Qed.

Definition codeApart b a :=
  forall i j, (i < 140)%nat -> (j < 8)%nat -> imagePC b i <> offset a j.

Lemma store_keeps_image b m a v :
  CodeImage b m -> codeApart b a -> CodeImage b (store 8 m a (U v)).
Proof.
  intros Loaded Apart i Bound. rewrite store_word_frame.
  - apply Loaded; exact Bound.
  - intros j J. apply Apart; assumption.
Qed.

Definition scratch d := add (regs d R8) (W allocation).
Definition returnSlot d := offset (scratch d) 8.
Definition saveMemory d := store 8 (dmem d) (scratch d) (U (regs d R15)).
Definition entryMemory d target := store 8 (saveMemory d) (returnSlot d) (U target).
Definition callMemory b d target :=
  store 8 (entryMemory d target) (regs d RSP) (U (imagePC b 55)).

Lemma adjacent_saves d : DisjointWords (scratch d) (returnSlot d).
Proof.
  intros i j I J E. unfold returnSlot in E. rewrite offset_add in E.
  pose proof (@offset_injective (scratch d) i (8+j)%nat
    ltac:(unfold wordModulus; lia) ltac:(unfold wordModulus; lia) E). lia.
Qed.
Lemma stack_round_trip sp : sub (add sp (W 8)) (W 8) = sp.
Proof.
  apply U_injective; rewrite sub_unsigned, add_unsigned.
  rewrite Zminus_mod_idemp_l by (unfold wordModulus; lia).
  replace (U sp + U (W 8) - U (W 8)) with (U sp) by ring.
  apply Z.mod_small, U_range.
Qed.
Lemma addr_rax_zero d : addr d (Addr RAX None 0) = regs d RAX.
Proof.
  change (W (U (regs d RAX) + 0 + 0) = regs d RAX).
  rewrite !Z.add_0_r. apply W_U.
Qed.
Lemma addr_rax_eight d : addr d (Addr RAX None 8) = offset (regs d RAX) 8.
Proof.
  change (W (U (regs d RAX) + 8 + 0) = W (U (regs d RAX) + 8)).
  now rewrite Z.add_0_r.
Qed.

(** The physical caller supplies three owned words. The two scratch
    words are adjacent by construction, so their separation is derived. *)
Record EntryMemory b d target : Prop := {
  owns_scratch : exists old, load 8 (dmem d) (scratch d) = Some old;
  owns_second : exists old, load 8 (dmem d) (returnSlot d) = Some old;
  caller_word : load 8 (dmem d) (regs d RSP) = Some (U target);
  scratch_stack : DisjointWords (scratch d) (regs d RSP);
  second_stack : DisjointWords (returnSlot d) (regs d RSP);
  scratch_code : codeApart b (scratch d);
  second_code : codeApart b (returnSlot d);
  stack_code : codeApart b (regs d RSP)
}.

Definition pointed d :=
  setReg (setFlags (setReg (compared d) RAX (W allocation))
    (addFlags (regs d R8) (W allocation) (scratch d))) RAX (scratch d).
Definition saved d := setMem (pointed d) (saveMemory d).
Definition popped d target :=
  setReg (setReg (saved d) RSP (add (regs d RSP) (W 8))) R11 target.
Definition prepared d target :=
  setReg (setReg (setMem (popped d target) (entryMemory d target))
    R15 (regs d R8)) R9 (W allocation).
Definition called b d target :=
  setMem (setReg (prepared d target) RSP (regs d RSP)) (callMemory b d target).

Lemma guard_falls_through d : driverNeed <= U (regs d R9) ->
  test CB (status (compared d)) = false.
Proof.
  intro H. unfold compared; cbn [status setFlags]. rewrite cmp_unsigned_below.
  apply Z.ltb_ge. change (6253472382992 <= U (regs d R9)). exact H.
Qed.

(** The first five instructions include the size comparison and the
    unsigned fallthrough, including the equality case. *)
Lemma reach_scratch b d Q n : ImageFits b -> CodeImage b (dmem d) ->
  driverNeed <= U (regs d R9) ->
  steps b n Q (State (pointed d) (imagePC b 28)) ->
  steps b (5 + n) Q (State d (imagePC b 0)).
Proof.
  intros Fits Loaded Large Next.
  eapply instruction_step with (op := Mov64 (Reg RAX) (Imm driverNeed))
    (next := imagePC b 10).
  { rewrite fetch_window by (try assumption; lia). reflexivity. }
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply instruction_step with (op := Cmp (Reg R9) (RM (Reg RAX)))
    (next := imagePC b 13).
  { rewrite fetch_window by (try exact Fits; try exact Loaded; lia). reflexivity. }
  cbn [interp]. rewrite readReg64. cbn [readOp]. rewrite readReg64.
  change (steps b (3 + n) Q (State (compared d) (imagePC b 13))).
  eapply instruction_step; [apply fetch_guard_branch; [exact Fits|exact Loaded]|].
  cbn [interp]. rewrite guard_falls_through by exact Large. cbn [All].
  eapply instruction_step with (op := Mov64 (Reg RAX) (Imm allocation))
    (next := imagePC b 25).
  { rewrite fetch_window by (try exact Fits; try exact Loaded; lia). reflexivity. }
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply instruction_step with (op := Bin Add (Reg RAX) (RM (Reg R8)))
    (next := imagePC b 28).
  { rewrite fetch_window by (try exact Fits; try exact Loaded; lia). reflexivity. }
  cbn [interp readOp]. rewrite readReg64, readReg64, writeReg64. exact Next.
Qed.

(** Match the memory operations as a whole when applying frame lemmas. *)
Local Opaque store load W U.
Lemma save_and_prepare b d target Q n :
  ImageFits b -> CodeImage b (dmem d) -> EntryMemory b d target ->
  steps b n Q (State (prepared d target) (imagePC b 50)) ->
  steps b (5 + n) Q (State (pointed d) (imagePC b 28)).
Proof.
  intros Fits Loaded Frame Next.
  assert (SavedImage : CodeImage b (saveMemory d)).
  { exact (@store_keeps_image b (dmem d) (scratch d) (regs d R15) Loaded (scratch_code Frame)). }
  assert (ReadyImage : CodeImage b (entryMemory d target)).
  { exact (@store_keeps_image b (saveMemory d) (returnSlot d) target SavedImage (second_code Frame)). }
  eapply instruction_step with
    (op := Mov64 (Mem (Addr RAX None 0)) (RM (Reg R15))) (next := imagePC b 31).
  { rewrite fetch_window by (try exact Fits; try exact Loaded; lia). reflexivity. }
  cbn [interp readOp]. rewrite readReg64. cbn [writeRM].
  apply writeMem_wp. rewrite addr_rax_zero. split; [exact (owns_scratch Frame)|].
  change (steps b (4 + n) Q (State (saved d) (imagePC b 31))).
  eapply instruction_step with (op := Pop (Reg R11)) (next := imagePC b 33).
  { rewrite fetch_window by (try exact Fits; try exact SavedImage; lia). reflexivity. }
  cbn [interp]. apply readMem_wp. exists (U target). split.
  { change (load 8 (saveMemory d) (regs d RSP) = Some (U target)).
    unfold saveMemory. rewrite store_preserves_disjoint_word by exact (scratch_stack Frame).
    exact (caller_word Frame). }
  rewrite W_U, writeReg64.
  change (steps b (3 + n) Q (State (popped d target) (imagePC b 33))).
  eapply instruction_step with
    (op := Mov64 (Mem (Addr RAX None 8)) (RM (Reg R11))) (next := imagePC b 37).
  { rewrite fetch_window by (try exact Fits; try exact SavedImage; lia). reflexivity. }
  cbn [interp readOp]. rewrite readReg64. cbn [writeRM].
  apply writeMem_wp. rewrite addr_rax_eight. split.
  { change (exists old, load 8 (saveMemory d) (returnSlot d) = Some old).
    unfold saveMemory. rewrite store_preserves_disjoint_word by apply adjacent_saves.
    exact (owns_second Frame). }
  change (steps b (2 + n) Q
    (State (setMem (popped d target) (entryMemory d target)) (imagePC b 37))).
  eapply instruction_step with (op := Mov64 (Reg R15) (RM (Reg R8))) (next := imagePC b 40).
  { rewrite fetch_window by (try exact Fits; try exact ReadyImage; lia). reflexivity. }
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply instruction_step with (op := Mov64 (Reg R9) (Imm allocation)) (next := imagePC b 50).
  { rewrite fetch_window by (try exact Fits; try exact ReadyImage; lia). reflexivity. }
  cbn [interp readOp]. rewrite writeReg64. exact Next.
Qed.

Lemma enter_phase_a b d target (Q : state -> Prop) :
  ImageFits b -> CodeImage b (dmem d) -> EntryMemory b d target ->
  Q (State (called b d target) (phaseA b)) ->
  steps b 1 Q (State (prepared d target) (imagePC b 50)).
Proof.
  intros Fits Loaded Frame Next.
  eapply instruction_step; [apply fetch_first_call; [exact Fits|]|].
  { change (CodeImage b (entryMemory d target)). apply store_keeps_image.
    - apply store_keeps_image; [exact Loaded|exact (scratch_code Frame)].
    - exact (second_code Frame). }
  cbn [interp]. apply writeMem_wp.
  change ((exists old, load 8 (entryMemory d target)
      (sub (add (regs d RSP) (W 8)) (W 8)) = Some old) /\
    Q (State (setMem (setReg (prepared d target) RSP (sub (add (regs d RSP) (W 8)) (W 8)))
      (store 8 (entryMemory d target) (sub (add (regs d RSP) (W 8)) (W 8))
        (U (imagePC b 55)))) (phaseA b))).
  rewrite stack_round_trip. split; [|exact Next].
  exists (U target). unfold entryMemory, saveMemory.
  rewrite store_preserves_disjoint_word by exact (second_stack Frame).
  rewrite store_preserves_disjoint_word by exact (scratch_stack Frame).
  exact (caller_word Frame).
Qed.

Definition FirstCallResult b d target (s : state) :=
  pc s = phaseA b /\
  regs (machine s) RSP = regs d RSP /\
  regs (machine s) RAX = scratch d /\
  regs (machine s) R11 = target /\
  regs (machine s) R15 = regs d R8 /\
  regs (machine s) R9 = W allocation /\
  (forall r, r <> RAX -> r <> R11 -> r <> R15 -> r <> R9 ->
    regs (machine s) r = regs d r) /\
  zmms (machine s) = zmms d /\
  dmem (machine s) = callMemory b d target /\
  load 8 (dmem (machine s)) (scratch d) = Some (U (regs d R15)) /\
  load 8 (dmem (machine s)) (returnSlot d) = Some (U target) /\
  load 8 (dmem (machine s)) (regs d RSP) = Some (U (imagePC b 55)) /\
  CodeImage b (dmem (machine s)).

Lemma called_result b d target : CodeImage b (dmem d) -> EntryMemory b d target ->
  FirstCallResult b d target (State (called b d target) (phaseA b)).
Proof.
  intros Loaded Frame. unfold FirstCallResult.
  repeat split; try reflexivity.
  - intros r AX V11 V15 V9. destruct r; try contradiction; reflexivity.
  - change (load 8 (callMemory b d target) (scratch d) = Some (U (regs d R15))).
    unfold callMemory, entryMemory, saveMemory.
    rewrite store_preserves_disjoint_word by (apply disjoint_words_sym; exact (scratch_stack Frame)).
    rewrite store_preserves_disjoint_word by (apply disjoint_words_sym; apply adjacent_saves).
    apply load_store_word.
  - change (load 8 (callMemory b d target) (returnSlot d) = Some (U target)).
    unfold callMemory, entryMemory.
    rewrite store_preserves_disjoint_word by (apply disjoint_words_sym; exact (second_stack Frame)).
    apply load_store_word.
  - change (load 8 (callMemory b d target) (regs d RSP) = Some (U (imagePC b 55))).
    apply load_store_word.
  - change (CodeImage b (callMemory b d target)).
    apply store_keeps_image; [|exact (stack_code Frame)].
    apply store_keeps_image; [|exact (second_code Frame)].
    apply store_keeps_image; [exact Loaded|exact (scratch_code Frame)].
Qed.

Theorem actual_driver_enters_first_call b d target :
  ImageFits b -> CodeImage b (dmem d) ->
  driverNeed <= U (regs d R9) -> EntryMemory b d target ->
  steps b 11 (FirstCallResult b d target) (State d (imagePC b 0)).
Proof.
  intros Fits Loaded Large Frame.
  apply reach_scratch with (n := 6%nat); [exact Fits|exact Loaded|exact Large|].
  apply save_and_prepare with (n := 1%nat) (target := target);
    [exact Fits|exact Loaded|exact Frame|].
  apply enter_phase_a; [exact Fits|exact Loaded|exact Frame|].
  apply called_result; assumption.
Qed.
Print Assumptions actual_driver_enters_first_call.
End X64DriverEntryBytes.
