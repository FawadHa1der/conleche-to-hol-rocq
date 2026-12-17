(** The prologue and burn/call segments use their original byte fetches
    in the current memory. All seven stores are followed by new reads.
    The branch to ca_exhausted is accounted for before specializing fuel. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership
  X64CallHoare X64StoreValues X64DeclineBytes X64SetupStoreBytes X64SetupTailBytes
  X64EnterPrologueBytes X64CheckerCallBytes X64CheckerDispatch X64DecodeChecker X64SizedImage
  X64ExecutionBound X64GuardNumericBytes X64StoreNumericBytes X64StoreNumericSplit
  X64MatchedSegment AguaLCompilerFuel
  AguaL AguaLTable AguaLCompilerLeaf AguaLCompileProgram AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLEntryIncomingABI AguaLTrampolineInput AguaLTrampolineSave
  AguaLTrampolineSaveMemory AguaLTrampolineSaveInput AguaLTrampolinePush
  AguaLTrampolinePushInput AguaLTrampolineSetup AguaLTrampolineSetupInput
  AguaLTrampolineEntering.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership
  X64CallHoare X64StoreValues X64DeclineBytes X64SetupStoreBytes X64SetupTailBytes
  X64EnterPrologueBytes X64CheckerCallBytes X64CheckerDispatch X64DecodeChecker X64SizedImage
  X64ExecutionBound X64GuardNumericBytes X64StoreNumericBytes X64StoreNumericSplit
  X64MatchedSegment AguaLCompilerFuel
  AguaLTable AguaLCompilerLeaf AguaLCompileProgram AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLEntryIncomingABI AguaLTrampolineInput AguaLTrampolineSave
  AguaLTrampolineSaveMemory AguaLTrampolineSaveInput AguaLTrampolinePush
  AguaLTrampolinePushInput AguaLTrampolineSetup AguaLTrampolineSetupInput
  AguaLTrampolineEntering.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64EnterNumeric.

Definition prologueTick s := execute (prologueExecutable (dmem (machine s))) s.
Definition callTick b s := execute (callExecutable b (dmem (machine s))) s.
Definition EnterPath b := Lockstep prologueTick b.
Definition CallPath b := Lockstep (callTick b) b.

Definition enter_post := drive_post prologueTick prologueRun
  (fun _ _ H => H) (fun _ _ _ H => H).
Definition call_post_bits b := drive_post (callTick b) (callRun b)
  (fun _ _ H => H) (fun _ _ _ H => H).

Definition EnterEncoding b i width op :=
  Encodes i width op /\ (i < 51)%nat /\
  decodeAt noLabels (targetName op) (prologuePC b i) (piece i width) = Some (op,width).

Lemma enter_step b n Q d i width op : PrologueFits b -> EnterImage b (dmem d) ->
  EnterEncoding b i width op ->
  Fixed (EffectAt noLabels (prologuePC b i) (prologuePC b (i + width)) op d) ->
  All (EnterPath b n Q)
    (interp noLabels (prologuePC b (i + width)) op d
      (fun t => Done (State t (prologuePC b (i + width)))) (fun a t => Done (State t a))) ->
  EnterPath b (Datatypes.S n) Q (State d (prologuePC b i)).
Proof.
  intros Fits Loaded [[Size [Width Decode]] [I Full]] Stable Next.
  pose proof (piece_loaded b _ i width Loaded) as Bytes.
  eapply locked_step with (next := prologuePC b (i+width)) (op := op) (symbols := noLabels)
    (width := width) (xs := piece i width);
    [|exact Bytes|exact Size|lia| |exact Full| |exact Stable|exact Next].
  - unfold InText. rewrite prologue_unsigned by (try exact Fits; lia). lia.
  - unfold prologuePC. apply offset_add.
  - destruct (current_prefix 10 _ _ _ Bytes ltac:(rewrite Size; exact Width)) as [rest Window].
    unfold prologueTick, execute, prologueExecutable. cbn [fetch machine pc].
    unfold prologueFetch. rewrite Window, Decode. unfold prologuePC. rewrite offset_add. reflexivity.
Qed.

Local Ltac enter_op :=
  split; [split; [reflexivity|split; [lia|intro rest; reflexivity]]|split; [lia|reflexivity]].

Lemma match_save b n Q d i r z :
  PrologueFits b -> EnterImage b (dmem d) -> EnterEncoding b i 7 (saveOp r z) ->
  Writable b (dmem d) (addr d (slot RDI z)) ->
  (EnterImage b (dmem (storedValue 8 d (slot RDI z) (regs d r))) ->
    EnterPath b n Q (State (storedValue 8 d (slot RDI z) (regs d r)) (prologuePC b (i + 7)))) ->
  EnterPath b (Datatypes.S n) Q (State d (prologuePC b i)).
Proof.
  intros Fits Loaded Op [Owned Apart] Next. eapply enter_step; [exact Fits|exact Loaded|exact Op| |].
  { unfold EffectAt. cbn [saveOp interp readOp]. rewrite readReg64. cbn [writeRM].
    apply stable_write. }
  cbn [saveOp interp readOp]. rewrite readReg64. cbn [writeRM].
  apply writeMem_wp. split; [exact Owned|]. cbn [All]. apply Next.
  apply keep_enter; assumption.
Qed.
Lemma match_saves b G sp target d n Q :
  PrologueFits b -> EnterImage b (dmem d) -> ProloguePlacement b G sp ->
  args (layoutTable G) = 43008 -> TrampolineInput G [] sp target d ->
  (EnterImage b (dmem (saveState (layoutTable G) 0 d)) ->
    EnterPath b n Q (State (saveState (layoutTable G) 0 d) (prologuePC b 28))) ->
  EnterPath b (4 + n) Q (State d (prologuePC b 0)).
Proof.
  intros Fits Loaded Place Args Input Next.
  assert (Save : saveOffset (layoutTable G) 0 = 43008).
  { unfold saveOffset. now rewrite Args. }
  pose proof (save_slot b G sp target d 0 Place Input ltac:(lia)) as S0.
  cbn [Z.of_nat] in S0. rewrite Z.mul_0_r, Z.add_0_r in S0.
  pose proof (save_slot b G sp target d 1 Place Input ltac:(lia)) as S1.
  pose proof (save_slot b G sp target d 2 Place Input ltac:(lia)) as S2.
  pose proof (save_slot b G sp target d 3 Place Input ltac:(lia)) as S3.
  eapply match_save with (r := R15) (z := saveOffset (layoutTable G) 0);
    [exact Fits|exact Loaded|rewrite Save; enter_op|exact S0|]. intro L1.
  eapply match_save with (r := RBX) (z := saveOffset (layoutTable G) 0 + 8);
    [exact Fits|exact L1|rewrite Save; enter_op|apply later_slot; exact S1|]. intro L2.
  eapply match_save with (r := R12) (z := saveOffset (layoutTable G) 0 + 16);
    [exact Fits|exact L2|rewrite Save; enter_op|apply later_slot, later_slot; exact S2|]. intro L3.
  eapply match_save with (r := R13) (z := saveOffset (layoutTable G) 0 + 24);
    [exact Fits|exact L3|rewrite Save; enter_op|apply later_slot, later_slot, later_slot; exact S3|].
  exact Next.
Qed.

Lemma match_push b n Q d i width r :
  PrologueFits b -> EnterImage b (dmem d) -> EnterEncoding b i width (pushOp r) ->
  Writable b (dmem d) (callSP d) ->
  (EnterImage b (dmem (callState d (regs d r))) ->
    EnterPath b n Q (State (callState d (regs d r)) (prologuePC b (i + width)))) ->
  EnterPath b (Datatypes.S n) Q (State d (prologuePC b i)).
Proof.
  intros Fits Loaded Op [Owned Apart] Next. eapply enter_step; [exact Fits|exact Loaded|exact Op| |].
  { unfold EffectAt. cbn [pushOp interp readOp]. rewrite readReg64.
    unfold writeMem. destruct (load 8 (dmem d) (sub (regs d RSP) (W 8))); exact I. }
  cbn [pushOp interp readOp]. rewrite readReg64. apply writeMem_wp.
  split; [exact Owned|]. cbn [All]. apply Next. apply keep_enter; assumption.
Qed.
Lemma match_pushes b G sp d n Q :
  PrologueFits b -> EnterImage b (dmem d) -> ProloguePlacement b G sp ->
  U (regs d RSP) = Z.of_nat sp -> (24 <= sp)%nat -> PushOwned d ->
  (EnterImage b (dmem (pushedState d)) ->
    EnterPath b n Q (State (pushedState d) (prologuePC b 32))) ->
  EnterPath b (3 + n) Q (State d (prologuePC b 28)).
Proof.
  intros Fits Loaded Place SP Room [O0 [O1 O2]] Next.
  destruct (@push_coordinates d sp SP Room) as [A0 [A1 [A2 _]]].
  assert (Away : forall x, (sp - 24 <= x /\ x + 8 <= sp)%nat -> enterApart b (address x)).
  { intros x X i j I J. rewrite address_offset. apply Place; [exact I|right; lia]. }
  eapply match_push with (r := RBP) (width := 1%nat); [exact Fits|exact Loaded|enter_op| |].
  { split; [exact O0|rewrite A0; apply Away; lia]. }
  intro L1. change (EnterImage b (dmem (pushOne d))) in L1.
  change (EnterPath b (2 + n) Q (State (pushOne d) (prologuePC b 29))).
  eapply match_push with (r := R14) (width := 2%nat); [exact Fits|exact L1|enter_op| |].
  { split; [|rewrite A1; apply Away; lia].
    eapply ownership_load; [apply store_ownership|exact O1]. }
  intro L2. change (EnterImage b (dmem (pushTwo d))) in L2.
  change (EnterPath b (1 + n) Q (State (pushTwo d) (prologuePC b 31))).
  eapply match_push with (r := RDI) (width := 1%nat); [exact Fits|exact L2|enter_op| |exact Next].
  split; [|rewrite A2; apply Away; lia].
  eapply ownership_load; [apply store_ownership|].
  eapply ownership_load; [apply store_ownership|exact O2].
Qed.

Lemma match_stack b t d top (Q : state -> Prop) :
  PrologueFits b -> EnterImage b (dmem d) -> args t = 43008 ->
  load 8 (dmem d) (regs d RDI) = Some (U top) ->
  Q (State (setupState t d top) (prologuePC b 51)) ->
  EnterPath b 5 Q (State d (prologuePC b 32)).
Proof.
  intros Fits Loaded Args Top Next.
  eapply enter_step with (op := moveOp RBP RSP) (width := 3%nat);
    [exact Fits|exact Loaded|enter_op|exact I|].
  cbn [moveOp interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply enter_step with (op := moveOp R15 RDI) (width := 3%nat);
    [exact Fits|exact Loaded|enter_op|exact I|].
  cbn [moveOp interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply enter_step with (op := moveOp R14 RSI) (width := 3%nat);
    [exact Fits|exact Loaded|enter_op|exact I|].
  cbn [moveOp interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply enter_step with (op := Mov64 (Reg RSP) (RM (Mem (slot R15 0)))) (width := 3%nat);
    [exact Fits|exact Loaded|enter_op| |].
  { unfold EffectAt. cbn [interp readOp readRM]. apply stable_read. intro v. exact I. }
  cbn [interp readOp readRM]. apply readMem_wp. exists (U top). split.
  - change (load 8 (dmem d) (W (U (regs d RDI) + 0 + 0)) = Some (U top)).
    rewrite !Z.add_0_r, W_U. exact Top.
  - rewrite W_U, writeReg64. cbn [All].
    eapply enter_step with (op := Lea RSI (slot R15 (args t))) (width := 7%nat);
      [exact Fits|exact Loaded|rewrite Args; enter_op|exact I|exact Next].
Qed.

(** The table load follows from the original input and both intervening
    save-area frames. No stack-top value is assumed after the pushes. *)
Theorem matched_setup b G sp target d (Q : state -> Prop) :
  PrologueFits b -> EnterImage b (dmem d) -> ProloguePlacement b G sp -> LayoutOk G ->
  args (layoutTable G) = 43008 -> TrampolineInput G [] sp target d ->
  (EnterImage b (dmem (setupInput G 0 d)) ->
    Q (State (setupInput G 0 d) (prologuePC b 51))) ->
  EnterPath b 12 Q (State d (enterPC b)).
Proof.
  intros Fits Loaded Place Layout Args Input Next.
  assert (Start : prologuePC b 0 = enterPC b) by apply offset_zero.
  rewrite <- Start.
  eapply match_saves with (n := 8%nat); [exact Fits|exact Loaded|exact Place|exact Args|exact Input|].
  intro Saved.
  eapply match_pushes with (n := 5%nat);
    [exact Fits|exact Saved|exact Place|exact (input_stack Input)|exact (input_stack_room Input)|
     exact (@input_saved_push_owned G 0 [] sp target d Input)|].
  intro Pushed.
  change (EnterImage b (dmem (savedPushed G 0 d))) in Pushed.
  change (EnterPath b 5 Q (State (savedPushed G 0 d) (prologuePC b 32))).
  eapply match_stack with (top := address (stackHigh G)); [exact Fits|exact Pushed|exact Args| |].
  - assert (Base : regs (savedPushed G 0 d) RDI = address (tableAddress G)).
    { rewrite saved_pushed_other by discriminate.
      rewrite <- (W_U (regs d RDI)), (input_table Input). reflexivity. }
    rewrite Base. exact (@input_push_top G 0 [] sp target d Layout (input_count Input) Input).
  - apply Next. rewrite setup_input_memory. exact Pushed.
Qed.


Lemma call_inside b i : DispatchFits b -> (i < 11)%nat ->
  InText b (offset (burnPC b) i).
Proof.
  intros [Lo Hi] I.
  assert (Here : offset (burnPC b) i = W (b + 1763525 + Z.of_nat i)).
  { unfold offset, burnPC. now rewrite U_W, W_add_mod. }
  unfold InText. rewrite Here, U_W, Z.mod_small by lia. lia.
Qed.

Lemma call_step_matched b n Q d p xs op :
  InText b p -> BytesAt (dmem d) p xs -> (List.length xs <= 5)%nat ->
  (forall rest, decodeCall b p (xs ++ rest) = Some (op,List.length xs)) ->
  decodeAt (callLabels b) (targetName op) p xs = Some (op,List.length xs) ->
  Fixed (EffectAt (callLabels b) p (offset p (List.length xs)) op d) ->
  All (CallPath b n Q) (interp (callLabels b) (offset p (List.length xs)) op d
    (fun t => Done (State t (offset p (List.length xs)))) (fun a t => Done (State t a))) ->
  CallPath b (Datatypes.S n) Q (State d p).
Proof.
  intros Inside Loaded Width Decode Full Stable Next.
  eapply locked_step with (next := offset p (List.length xs)) (symbols := callLabels b)
    (op := op) (xs := xs) (width := List.length xs);
    [exact Inside|exact Loaded|reflexivity|lia|reflexivity|exact Full| |exact Stable|exact Next].
  destruct (current_prefix 5 _ _ _ Loaded Width) as [rest Window].
  unfold callTick, execute, callExecutable. cbn [fetch machine pc].
  unfold callFetch. rewrite Window, Decode. reflexivity.
Qed.

Lemma numeric_below b :
  decodeAt (callLabels b) (targetName (JumpIf CB "ca_exhausted"))
    (offset (burnPC b) 4) belowBytes = Some (JumpIf CB "ca_exhausted",2%nat).
Proof.
  change ((if eqb (add (offset (offset (burnPC b) 4) 2) (W 7)) (exhaustedPC b)
    then Some (JumpIf CB "ca_exhausted",2%nat) else None) = Some (JumpIf CB "ca_exhausted",2%nat)).
  rewrite relative_address, rel_target.
  change ((if eqb (exhaustedPC b) (exhaustedPC b)
    then Some (JumpIf CB "ca_exhausted",2%nat) else None) = Some (JumpIf CB "ca_exhausted",2%nat)).
  now rewrite eqb_refl.
Qed.

Lemma numeric_call b :
  decodeAt (callLabels b) (targetName (Call "ca_f_check"))
    (offset (burnPC b) 6) callBytes = Some (Call "ca_f_check",5%nat).
Proof.
  change ((if eqb (add (offset (offset (burnPC b) 6) 5) (W 80732)) (checkPC b)
    then Some (Call "ca_f_check",5%nat) else None) = Some (Call "ca_f_check",5%nat)).
  rewrite relative_address, rel_target.
  change ((if eqb (checkPC b) (checkPC b)
    then Some (Call "ca_f_check",5%nat) else None) = Some (Call "ca_f_check",5%nat)).
  now rewrite eqb_refl.
Qed.

Theorem matched_burn b d n Q :
  DispatchFits b -> BytesAt (dmem d) (burnPC b) (subBytes ++ belowBytes) ->
  CallPath b n Q (State (burned d) (if U (regs d R14) =? 0
    then exhaustedPC b else offset (burnPC b) 6)) ->
  CallPath b (2+n) Q (State d (burnPC b)).
Proof.
  intros Fits Loaded Next. destruct (bytes_split _ _ _ _ Loaded) as [SubCode Below].
  pose proof (call_inside b O Fits ltac:(lia)) as Inside. rewrite offset_zero in Inside.
  eapply call_step_matched with (xs:=subBytes) (op:=Bin Sub (Reg R14) (Imm 1));
    [exact Inside|exact SubCode|cbn [subBytes List.length]; lia|intros; reflexivity|reflexivity|exact I|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  change (CallPath b (Datatypes.S n) Q (State (burned d) (offset (burnPC b) 4))).
  eapply call_step_matched with (xs:=belowBytes) (op:=JumpIf CB "ca_exhausted");
    [exact (call_inside b 4 Fits ltac:(lia))|exact Below|cbn [belowBytes List.length]; lia|
     apply below_decoded|exact (numeric_below b)|apply stable_branch|].
  cbn [interp]. rewrite empty_carry,offset_add.
  destruct (U (regs d R14) =? 0); exact Next.
Qed.

Lemma matched_invoke b d (Q:state -> Prop) :
  DispatchFits b -> BytesAt (dmem d) (offset (burnPC b) 6) callBytes ->
  (exists old, load 8 (dmem d) (callSP d) = Some old) ->
  Q (State (callState d (afterCall b)) (checkPC b)) ->
  CallPath b 1 Q (State d (offset (burnPC b) 6)).
Proof.
  intros Fits Code Owned Next.
  eapply call_step_matched with (xs:=callBytes) (op:=Call "ca_f_check");
    [exact (call_inside b 6 Fits ltac:(lia))|exact Code|cbn [callBytes List.length]; lia|
     apply call_decoded|exact (numeric_call b)| |].
  { unfold EffectAt. cbn [interp]. apply stable_write. }
  rewrite call_return_pc. cbn [interp].
  exact (call_write Q d (afterCall b) (checkPC b) Owned Next).
Qed.

Theorem matched_call b d (Q:state -> Prop) :
  DispatchFits b -> BytesAt (dmem d) (burnPC b) checkerCallBytes ->
  0 < U (regs d R14) ->
  (exists old, load 8 (dmem d) (callSP d) = Some old) ->
  Q (State (callState (burned d) (afterCall b)) (checkPC b)) ->
  CallPath b 3 Q (State d (burnPC b)).
Proof.
  intros Fits Loaded Fuel Owned Next. unfold checkerCallBytes in Loaded.
  rewrite app_assoc in Loaded.
  destruct (bytes_split _ _ _ _ Loaded) as [Burn CallCode].
  eapply matched_burn with (n:=1%nat); [exact Fits|exact Burn|].
  assert (Nonzero : (U (regs d R14) =? 0) = false) by (apply Z.eqb_neq; lia).
  rewrite Nonzero.
  apply matched_invoke; [exact Fits| | |].
  - rewrite burned_memory. exact CallCode.
  - rewrite burned_memory. unfold callSP. rewrite burned_frame by discriminate. exact Owned.
  - exact Next.
Qed.
End X64EnterNumeric.
