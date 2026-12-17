(** Replay the previously decoded path under effect equality, using
    exactly the same memory frames, opcode bytes and guard conditions.
    The four memory writes are followed by fresh byte reads. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith
  micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64Abi X64DeclineBytes X64DeclineUnified X64DriverEntryBytes X64DriverModeBytes
  X64SetupGuardBytes X64AlignedPrefix X64GuardNumericBytes AguaLAbiHead.
Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64Abi X64DeclineBytes X64DeclineUnified X64DriverEntryBytes X64DriverModeBytes
  X64SetupGuardBytes X64AlignedPrefix X64GuardNumericBytes AguaLAbiHead.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64GuardNumericRun.

Lemma entry_scratch b d Q n : ImageFits b -> CodeImage b (dmem d) ->
  driverNeed <= U (regs d R9) ->
  Checked b n Q (State (pointed d) (imagePC b 28)) ->
  Checked b (5 + n) Q (State d (imagePC b 0)).
Proof.
  intros Fits Loaded Large Next.
  eapply entry_step with (n := 10%nat) (op := Mov64 (Reg RAX) (Imm driverNeed));
    [lia|lia|exact Loaded|reflexivity| |].
  { rewrite fetch_window by (try assumption; lia). reflexivity. }
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply entry_step with (n := 3%nat) (op := Cmp (Reg R9) (RM (Reg RAX)));
    [lia|lia|exact Loaded|reflexivity| |].
  { rewrite fetch_window by (try exact Fits; try exact Loaded; lia). reflexivity. }
  cbn [interp]. rewrite readReg64. cbn [readOp]. rewrite readReg64.
  change (Checked b (3 + n) Q (State (compared d) (imagePC b 13))).
  eapply entry_step with (n := 2%nat); [lia|lia|exact Loaded|exact (entry_below b)| |].
  { apply fetch_guard_branch; [exact Fits|exact Loaded]. }
  cbn [interp]. rewrite guard_falls_through by exact Large. cbn [All].
  eapply entry_step with (n := 10%nat) (op := Mov64 (Reg RAX) (Imm allocation));
    [lia|lia|exact Loaded|reflexivity| |].
  { rewrite fetch_window by (try exact Fits; try exact Loaded; lia). reflexivity. }
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply entry_step with (n := 3%nat) (op := Bin Add (Reg RAX) (RM (Reg R8)));
    [lia|lia|exact Loaded|reflexivity| |].
  { rewrite fetch_window by (try exact Fits; try exact Loaded; lia). reflexivity. }
  cbn [interp readOp]. rewrite readReg64, readReg64, writeReg64. exact Next.
Qed.

(** Match the memory operations as a whole when applying frame lemmas. *)
Local Opaque store load W U.
Lemma entry_saves b d target Q n :
  ImageFits b -> CodeImage b (dmem d) -> EntryMemory b d target ->
  Checked b n Q (State (prepared d target) (imagePC b 50)) ->
  Checked b (5 + n) Q (State (pointed d) (imagePC b 28)).
Proof.
  intros Fits Loaded Frame Next.
  assert (SavedImage : CodeImage b (saveMemory d)).
  { exact (@store_keeps_image b (dmem d) (scratch d) (regs d R15) Loaded (scratch_code Frame)). }
  assert (ReadyImage : CodeImage b (entryMemory d target)).
  { exact (@store_keeps_image b (saveMemory d) (returnSlot d) target SavedImage (second_code Frame)). }
  eapply entry_step with (n := 3%nat) (op := Mov64 (Mem (Addr RAX None 0)) (RM (Reg R15)));
    [lia|lia|exact Loaded|reflexivity| |].
  { rewrite fetch_window by (try exact Fits; try exact Loaded; lia). reflexivity. }
  cbn [interp readOp]. rewrite readReg64. cbn [writeRM].
  apply writeMem_wp. rewrite addr_rax_zero. split; [exact (owns_scratch Frame)|].
  change (Checked b (4 + n) Q (State (saved d) (imagePC b 31))).
  eapply entry_step with (n := 2%nat) (op := Pop (Reg R11));
    [lia|lia|exact SavedImage|reflexivity| |].
  { rewrite fetch_window by (try exact Fits; try exact SavedImage; lia). reflexivity. }
  cbn [interp]. apply readMem_wp. exists (U target). split.
  { change (load 8 (saveMemory d) (regs d RSP) = Some (U target)).
    unfold saveMemory. rewrite store_preserves_disjoint_word by exact (scratch_stack Frame).
    exact (caller_word Frame). }
  rewrite W_U, writeReg64.
  change (Checked b (3 + n) Q (State (popped d target) (imagePC b 33))).
  eapply entry_step with (n := 4%nat) (op := Mov64 (Mem (Addr RAX None 8)) (RM (Reg R11)));
    [lia|lia|exact SavedImage|reflexivity| |].
  { rewrite fetch_window by (try exact Fits; try exact SavedImage; lia). reflexivity. }
  cbn [interp readOp]. rewrite readReg64. cbn [writeRM].
  apply writeMem_wp. rewrite addr_rax_eight. split.
  { change (exists old, load 8 (saveMemory d) (returnSlot d) = Some old).
    unfold saveMemory. rewrite store_preserves_disjoint_word by apply adjacent_saves.
    exact (owns_second Frame). }
  change (Checked b (2 + n) Q
    (State (setMem (popped d target) (entryMemory d target)) (imagePC b 37))).
  eapply entry_step with (n := 3%nat) (op := Mov64 (Reg R15) (RM (Reg R8)));
    [lia|lia|exact ReadyImage|reflexivity| |].
  { rewrite fetch_window by (try exact Fits; try exact ReadyImage; lia). reflexivity. }
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply entry_step with (n := 10%nat) (op := Mov64 (Reg R9) (Imm allocation));
    [lia|lia|exact ReadyImage|reflexivity| |].
  { rewrite fetch_window by (try exact Fits; try exact ReadyImage; lia). reflexivity. }
  cbn [interp readOp]. rewrite writeReg64. exact Next.
Qed.

Lemma entry_first_call b d target (Q : state -> Prop) :
  ImageFits b -> CodeImage b (dmem d) -> EntryMemory b d target ->
  Q (State (called b d target) (phaseA b)) ->
  Checked b 1 Q (State (prepared d target) (imagePC b 50)).
Proof.
  intros Fits Loaded Frame Next.
  assert (ReadyImage : CodeImage b (dmem (prepared d target))).
  { change (CodeImage b (entryMemory d target)). apply store_keeps_image.
    - apply store_keeps_image; [exact Loaded|exact (scratch_code Frame)].
    - exact (second_code Frame). }
  eapply entry_step with (n := 5%nat); [lia|lia|exact ReadyImage|exact (entry_call b)| |].
  { apply fetch_first_call; [exact Fits|exact ReadyImage]. }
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

Lemma mode_body b d (Q : state -> Prop) :
  ModeFits b -> ModeImage b (dmem d) -> regs d R9 = W allocation ->
  (exists old, load 8 (dmem d) (modeCell d) = Some old) ->
  modeApart b (modeCell d) ->
  Q (State (modeWritten d) (setupPC b)) ->
  Checked b 6 Q (State d (phaseA b)).
Proof.
  intros Fits Loaded Size Owned Apart Next. rewrite <- first_address.
  eapply X64GuardNumericBytes.mode_step with (n := 10%nat) (op := Mov64 (Reg RAX) (Imm allocation));
    [exact Fits|lia|lia|exact Loaded|reflexivity| |].
  { rewrite mode_fetch_window by (try assumption; lia). reflexivity. }
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply X64GuardNumericBytes.mode_step with (n := 3%nat) (op := Cmp (Reg R9) (RM (Reg RAX)));
    [exact Fits|lia|lia|exact Loaded|reflexivity| |].
  { rewrite mode_fetch_window by (try exact Fits; try exact Loaded; lia). reflexivity. }
  cbn [interp]. rewrite readReg64. cbn [readOp]. rewrite readReg64.
  change (Checked b 4 Q (State (modeCompared d) (modePC b 13))).
  eapply X64GuardNumericBytes.mode_step with (n := 6%nat);
    [exact Fits|lia|lia|exact Loaded|exact (mode_below b)| |].
  { apply mode_branch; [exact Fits|exact Loaded]. }
  cbn [interp]. rewrite passes_mode_guard by exact Size. cbn [All].
  eapply X64GuardNumericBytes.mode_step with (n := 7%nat) (op := Mov64 (Reg RAX) (Imm 3));
    [exact Fits|lia|lia|exact Loaded|reflexivity| |].
  { rewrite mode_fetch_window by (try exact Fits; try exact Loaded; lia). reflexivity. }
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply X64GuardNumericBytes.mode_step with (n := 7%nat) (op := Mov64 (Mem (Addr R8 None 42976)) (RM (Reg RAX)));
    [exact Fits|lia|lia|exact Loaded|reflexivity| |].
  { rewrite mode_fetch_window by (try exact Fits; try exact Loaded; lia). reflexivity. }
  cbn [interp readOp]. rewrite readReg64. cbn [writeRM].
  apply writeMem_wp. rewrite mode_address_store. split; [exact Owned|].
  change (Checked b 1 Q (State (modeWritten d) (modePC b 33))).
  assert (Written : ModeImage b (dmem (modeWritten d))).
  { change (ModeImage b (store 8 (dmem d) (modeCell d) (U (W 3)))).
    apply keep_mode; assumption. }
  eapply X64GuardNumericBytes.mode_step with (n := 5%nat);
    [exact Fits|lia|lia|exact Written|exact (mode_to_setup b)| |exact Next].
  apply mode_jump; [exact Fits|exact Written].
Qed.


Lemma guard_body b d (Q : state -> Prop) :
  GuardFits b -> GuardImage b (dmem d) -> HeadFitsW (W allocation) d ->
  Q (State (headStateW (W allocation) d) (guardPC b 39)) ->
  Checked b 7 Q (State d (setupPC b)).
Proof.
  intros Fits Loaded [Size [Input Pins]] Next. rewrite <- guard_start.
  apply Z.ltb_ge in Size. apply Z.ltb_ge in Input. apply Z.ltb_ge in Pins.
  eapply head_step with (n := 10%nat) (op := Mov64 (Reg RAX) (Imm allocation));
    [exact Fits|lia|lia|exact Loaded|reflexivity| |].
  { rewrite guard_fetch_window by (try assumption; lia). reflexivity. }
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply head_step with (n := 3%nat) (op := Cmp (Reg R9) (RM (Reg RAX)));
    [exact Fits|lia|lia|exact Loaded|reflexivity| |].
  { rewrite guard_fetch_window by (try exact Fits; try exact Loaded; lia). reflexivity. }
  cbn [interp]. rewrite readReg64. cbn [readOp]. rewrite readReg64.
  change (Checked b 5 Q
    (State (headSizedW (W allocation) d) (guardPC b 13))).
  eapply head_step with (n := 6%nat);
    [exact Fits|lia|lia|exact Loaded|exact (guard_below b)| |].
  { apply guard_size_jump; [exact Fits|exact Loaded]. }
  cbn [interp]. rewrite guard_size_test, Size. cbn [All].
  eapply head_step with (n := 4%nat) (op := Cmp (Reg RSI) (Imm 0));
    [exact Fits|lia|lia|exact Loaded|reflexivity| |].
  { rewrite guard_fetch_window by (try exact Fits; try exact Loaded; lia). reflexivity. }
  cbn [interp]. rewrite readReg64. cbn [readOp].
  change (Checked b 3 Q
    (State (headInputW (W allocation) d) (guardPC b 23))).
  eapply head_step with (n := 6%nat);
    [exact Fits|lia|lia|exact Loaded|exact (guard_negative_input b)| |].
  { apply guard_input_jump; [exact Fits|exact Loaded]. }
  cbn [interp]. rewrite guard_input_test, Input. cbn [All].
  eapply head_step with (n := 4%nat) (op := Cmp (Reg RCX) (Imm 0));
    [exact Fits|lia|lia|exact Loaded|reflexivity| |].
  { rewrite guard_fetch_window by (try exact Fits; try exact Loaded; lia). reflexivity. }
  cbn [interp]. rewrite readReg64. cbn [readOp].
  change (Checked b 1 Q (State (headStateW (W allocation) d) (guardPC b 33))).
  eapply head_step with (n := 6%nat);
    [exact Fits|lia|lia|exact Loaded|exact (guard_negative_pins b)| |].
  { apply guard_pins_jump; [exact Fits|exact Loaded]. }
  cbn [interp]. rewrite guard_pins_test, Pins. exact Next.
Qed.


Definition storesStart b d target :=
  State (headStateW (W allocation) (modeWritten (called b d target))) (guardPC b 39).

Lemma first_eleven b d target :
  ImageFits b -> CodeImage b (dmem d) -> driverNeed <= U (regs d R9) ->
  EntryMemory b d target ->
  Checked b 11 (eq (State (called b d target) (phaseA b))) (State d (imagePC b 0)).
Proof.
  intros Fits Loaded Large Frame.
  pose (EndAt := eq (State (called b d target) (phaseA b))).
  exact (entry_scratch b d EndAt 6 Fits Loaded Large
    (entry_saves b d target EndAt 1 Fits Loaded Frame
      (entry_first_call b d target EndAt Fits Loaded Frame eq_refl))).
Qed.

Lemma six_mode b d target :
  ModeFits b -> ModeImage b (dmem d) -> ModeFrame b d ->
  Checked b 6 (eq (State (modeWritten (called b d target)) (setupPC b)))
    (State (called b d target) (phaseA b)).
Proof.
  intros Fits Loaded Frame.
  apply mode_body; [exact Fits| |reflexivity| |exact (mode_callee_code Frame)|reflexivity].
  - change (ModeImage b (callMemory b d target)).
    unfold callMemory, entryMemory, saveMemory.
    apply keep_mode; [|exact (stack_callee_code Frame)].
    apply keep_mode; [|exact (second_callee_code Frame)].
    apply keep_mode; [exact Loaded|exact (scratch_callee_code Frame)].
  - change (exists old, load 8 (callMemory b d target) (modeCell d) = Some old).
    unfold callMemory, entryMemory, saveMemory.
    rewrite store_preserves_disjoint_word by (apply disjoint_words_sym; exact (mode_stack Frame)).
    rewrite store_preserves_disjoint_word by (apply disjoint_words_sym; apply mode_second).
    rewrite store_preserves_disjoint_word by (apply disjoint_words_sym; apply mode_scratch).
    exact (owns_mode Frame).
Qed.

Lemma seven_guard b d target :
  GuardFits b -> GuardImage b (dmem d) -> GuardSafe b d ->
  0 <= S (regs d RSI) -> 0 <= S (regs d RCX) ->
  Checked b 7 (eq (storesStart b d target))
    (State (modeWritten (called b d target)) (setupPC b)).
Proof.
  intros Fits Loaded Safe Input Pins.
  apply guard_body; [exact Fits| | |reflexivity].
  - change (GuardImage b (store 8 (callMemory b d target) (modeCell d) (U (W 3)))).
    unfold callMemory, entryMemory, saveMemory.
    apply keep_guard; [|apply Safe; right; right; right; reflexivity].
    apply keep_guard; [|apply Safe; right; right; left; reflexivity].
    apply keep_guard; [|apply Safe; right; left; reflexivity].
    apply keep_guard; [exact Loaded|apply Safe; left; reflexivity].
  - unfold HeadFitsW. split; [apply Z.le_refl|exact (conj Input Pins)].
Qed.

Theorem aligned_guard b d target :
  GuardFits b -> CodeImage b (dmem d) -> ModeImage b (dmem d) ->
  GuardImage b (dmem d) -> GuardSafe b d ->
  driverNeed <= U (regs d R9) -> EntryMemory b d target -> ModeFrame b d ->
  0 <= S (regs d RSI) -> 0 <= S (regs d RCX) ->
  Checked b 24 (eq (storesStart b d target)) (State d (imagePC b 0)).
Proof.
  intros Fits Code Mode Guard Safe Large Entry Frame Input Pins.
  assert (Start : ImageFits b).
  { destruct Fits as [Lo Hi]. unfold ImageFits, startVirtual. lia. }
  assert (AtMode : ModeFits b).
  { destruct Fits as [Lo Hi]. unfold ModeFits. lia. }
  refine (aligned_then (guardExecute b) (EarlyPC b) 11 13 _ _ _
    (first_eleven b d target Start Code Large Entry) _).
  intros u Equal. subst u.
  refine (aligned_then (guardExecute b) (EarlyPC b) 6 7 _ _ _
    (six_mode b d target AtMode Mode Frame) _).
  intros v Equal. subst v.
  exact (seven_guard b d target Fits Guard Safe Input Pins).
Qed.
End X64GuardNumericRun.
