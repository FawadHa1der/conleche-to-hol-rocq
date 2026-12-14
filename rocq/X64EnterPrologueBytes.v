(** ca_enter through the stack switch and argument-base LEA. These are
    checker.s lines 32808-32820 and the zero-parameter prefix of trampoline
    in Compiler/Compile.lean. The 51 bytes at file offset 0x1ad892, PIE
    virtual [0x1ae892,0x1ae8c5), have SHA256
    07c4fac40d836649b99f311a6103361368f08dfd39e2a1f7a09344937a8e7ec5
    in the ELF pinned by X64DeclineBytes. The first unexecuted instruction
    is SUB R14,1. ELF loading and hardware correspondence remain external. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership
  X64CallHoare X64StoreValues X64DeclineBytes X64SetupStoreBytes X64SetupTailBytes
  AguaL AguaLTable AguaLCompilerLeaf AguaLCompileProgram AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLEntryIncomingABI AguaLTrampolineInput AguaLTrampolineSave
  AguaLTrampolineSaveMemory AguaLTrampolineSaveInput AguaLTrampolinePush
  AguaLTrampolinePushInput AguaLTrampolineSetup AguaLTrampolineSetupInput
  AguaLTrampolineEntering.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership
  X64CallHoare X64StoreValues X64DeclineBytes X64SetupStoreBytes X64SetupTailBytes
  AguaLTable AguaLCompilerLeaf AguaLCompileProgram AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLEntryIncomingABI AguaLTrampolineInput AguaLTrampolineSave
  AguaLTrampolineSaveMemory AguaLTrampolineSaveInput AguaLTrampolinePush
  AguaLTrampolinePushInput AguaLTrampolineSetup AguaLTrampolineSetupInput
  AguaLTrampolineEntering.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64EnterPrologueBytes.

Definition prologueBytes : list Z := [
  76;137;191;0;168;0;0; 72;137;159;8;168;0;0;
  76;137;167;16;168;0;0; 76;137;175;24;168;0;0;
  85; 65;86; 87;
  72;137;229; 73;137;255; 73;137;246; 73;139;39;
  73;141;183;0;168;0;0].
Definition PrologueFits b := 0 <= b /\ b + 1763525 < wordModulus.
Definition prologuePC b i := offset (enterPC b) i.
Definition EnterImage b m := BytesAt m (enterPC b) (map B prologueBytes).
Definition ProloguePlacement b G sp :=
  forall i x, (i < 51)%nat ->
    (tableEnd G <= x < tableEnd G + 32 \/ sp - 24 <= x < sp)%nat ->
    prologuePC b i <> address x.
Definition enterApart b a :=
  forall i j, (i < 51)%nat -> (j < 8)%nat -> prologuePC b i <> offset a j.
Definition Writable b m a :=
  (exists old, load 8 m a = Some old) /\ enterApart b a.

Lemma prologue_address b i :
  prologuePC b i = W (b + 1763474 + Z.of_nat i).
Proof. unfold prologuePC, enterPC, offset. now rewrite U_W, W_add_mod. Qed.
Lemma prologue_unsigned b i : PrologueFits b -> (i <= 51)%nat ->
  U (prologuePC b i) = b + 1763474 + Z.of_nat i.
Proof.
  intros [Lo Hi] I. rewrite prologue_address, U_W, Z.mod_small by lia. reflexivity.
Qed.
Lemma keep_enter b m a v :
  EnterImage b m -> enterApart b a -> EnterImage b (store 8 m a (U v)).
Proof.
  intros Loaded Apart i x Cell. rewrite store_word_frame.
  - apply Loaded. exact Cell.
  - intros j J. apply Apart; [|exact J].
    change (i < List.length (map B prologueBytes))%nat.
    apply nth_error_Some. rewrite Cell. discriminate.
Qed.

(** The four ModR/M forms under REX.W[+R] use RDI+disp32. The LEA
    instead has REX.W+B and uses R15+disp32. Only the opcodes below
    are accepted. Unmapped or short payloads fail to decode. *)
Definition displacement32 a b c d := signExtend32 (littleEndian [a;b;c;d]).
Definition saveOp r z := Mov64 (Mem (slot RDI z)) (RM (Reg r)).
Definition pushOp r := Push (RM (Reg r)).
Definition moveOp dst src := Mov64 (Reg dst) (RM (Reg src)).
Definition decodePrologue (xs : list byte) : option (instruction * nat) :=
  match map UB xs with
  | 76 :: 137 :: 191 :: a :: b :: c :: d :: _ =>
    Some (saveOp R15 (displacement32 a b c d), 7%nat)
  | 72 :: 137 :: 159 :: a :: b :: c :: d :: _ =>
    Some (saveOp RBX (displacement32 a b c d), 7%nat)
  | 76 :: 137 :: 167 :: a :: b :: c :: d :: _ =>
    Some (saveOp R12 (displacement32 a b c d), 7%nat)
  | 76 :: 137 :: 175 :: a :: b :: c :: d :: _ =>
    Some (saveOp R13 (displacement32 a b c d), 7%nat)
  | 85 :: _ => Some (pushOp RBP, 1%nat)
  | 65 :: 86 :: _ => Some (pushOp R14, 2%nat)
  | 87 :: _ => Some (pushOp RDI, 1%nat)
  | 72 :: 137 :: 229 :: _ => Some (moveOp RBP RSP, 3%nat)
  | 73 :: 137 :: 255 :: _ => Some (moveOp R15 RDI, 3%nat)
  | 73 :: 137 :: 246 :: _ => Some (moveOp R14 RSI, 3%nat)
  | 73 :: 139 :: 39 :: _ => Some (Mov64 (Reg RSP) (RM (Mem (slot R15 0))), 3%nat)
  | 73 :: 141 :: 183 :: a :: b :: c :: d :: _ =>
    Some (Lea RSI (slot R15 (displacement32 a b c d)), 7%nat)
  | _ => None
  end.
Definition prologueFetch m p :=
  match decodePrologue (currentBytes m p 10) with
  | Some (op, width) => Some (op, offset p width)
  | None => None
  end.
Definition prologueExecutable m := Executable (fun _ => W 0) (prologueFetch m).
Fixpoint prologueRun (n : nat) (Q : state -> Prop) (s : state) : Prop :=
  match n with
  | O => Q s
  | Datatypes.S k =>
    All (prologueRun k Q) (execute (prologueExecutable (dmem (machine s))) s)
  end.
Definition piece i width := firstn width (skipn i (map B prologueBytes)).
Definition Encodes i width op :=
  List.length (piece i width) = width /\ (width <= 10)%nat /\
  forall rest, decodePrologue (piece i width ++ rest) = Some (op, width).
Lemma piece_loaded b m i width :
  EnterImage b m -> BytesAt m (prologuePC b i) (piece i width).
Proof.
  intro Loaded.
  assert (Rest : BytesAt m (prologuePC b i) (skipn i (map B prologueBytes))).
  { intros j x Cell. unfold prologuePC. rewrite offset_add. apply Loaded.
    now rewrite <- nth_error_skipn. }
  rewrite <- (firstn_skipn width (skipn i (map B prologueBytes))) in Rest.
  exact (proj1 (bytes_split _ _ _ _ Rest)).
Qed.
Lemma prologue_step b n Q d i width op : EnterImage b (dmem d) ->
  Encodes i width op ->
  All (prologueRun n Q)
    (interp (fun _ => W 0) (prologuePC b (i + width)) op d
      (fun t => Done (State t (prologuePC b (i + width)))) (fun a t => Done (State t a))) ->
  prologueRun (Datatypes.S n) Q (State d (prologuePC b i)).
Proof.
  intros Loaded [Size [Width Decode]] Next.
  pose proof (piece_loaded b _ i width Loaded) as Bytes.
  destruct (current_prefix 10 _ _ _ Bytes ltac:(rewrite Size; exact Width)) as [rest Window].
  cbn [prologueRun]. unfold execute, prologueExecutable. cbn [fetch machine pc].
  unfold prologueFetch. rewrite Window, Decode. unfold prologuePC. rewrite offset_add. exact Next.
Qed.
Local Ltac literal_op := split; [reflexivity|split; [lia|intro rest; reflexivity]].

(** All register saves execute against the same partial memory as fetch.
    Neither the ordering nor any saved word is supplied as a premise. *)
Lemma save_word b n Q d i r z :
  EnterImage b (dmem d) -> Encodes i 7 (saveOp r z) ->
  Writable b (dmem d) (addr d (slot RDI z)) ->
  (EnterImage b (dmem (storedValue 8 d (slot RDI z) (regs d r))) ->
    prologueRun n Q (State (storedValue 8 d (slot RDI z) (regs d r)) (prologuePC b (i + 7)))) ->
  prologueRun (Datatypes.S n) Q (State d (prologuePC b i)).
Proof.
  intros Loaded Op [Owned Apart] Next. eapply prologue_step; [exact Loaded|exact Op|].
  cbn [saveOp interp readOp]. rewrite readReg64. cbn [writeRM].
  apply writeMem_wp. split; [exact Owned|]. cbn [All]. apply Next.
  apply keep_enter; assumption.
Qed.
Lemma later_slot b d a v p : Writable b (dmem d) p ->
  Writable b (dmem (storedValue 8 d a v)) p.
Proof.
  intros [Own Away]. split; [|exact Away].
  eapply ownership_load; [apply store_ownership|exact Own].
Qed.
Lemma save_slot b G sp target d j :
  ProloguePlacement b G sp -> TrampolineInput G [] sp target d -> (j < 4)%nat ->
  Writable b (dmem d) (addr d (slot RDI (saveOffset (layoutTable G) 0 + 8 * Z.of_nat j))).
Proof.
  intros Place Input J.
  rewrite (@save_address G 0 d j (input_count Input) (input_table Input)), address_offset.
  split; [exact (@input_save_owned G [] sp target d j Input J)|].
  intros i k I K. rewrite address_offset. apply Place; [exact I|left; lia].
Qed.
Lemma save_prefix b G sp target d n Q :
  EnterImage b (dmem d) -> ProloguePlacement b G sp ->
  args (layoutTable G) = 43008 -> TrampolineInput G [] sp target d ->
  (EnterImage b (dmem (saveState (layoutTable G) 0 d)) ->
    prologueRun n Q (State (saveState (layoutTable G) 0 d) (prologuePC b 28))) ->
  prologueRun (4 + n) Q (State d (prologuePC b 0)).
Proof.
  intros Loaded Place Args Input Next.
  assert (Save : saveOffset (layoutTable G) 0 = 43008).
  { unfold saveOffset. now rewrite Args. }
  pose proof (save_slot b G sp target d 0 Place Input ltac:(lia)) as S0.
  cbn [Z.of_nat] in S0. rewrite Z.mul_0_r, Z.add_0_r in S0.
  pose proof (save_slot b G sp target d 1 Place Input ltac:(lia)) as S1.
  pose proof (save_slot b G sp target d 2 Place Input ltac:(lia)) as S2.
  pose proof (save_slot b G sp target d 3 Place Input ltac:(lia)) as S3.
  eapply save_word with (r := R15) (z := saveOffset (layoutTable G) 0);
    [exact Loaded|rewrite Save; literal_op|exact S0|]. intro L1.
  eapply save_word with (r := RBX) (z := saveOffset (layoutTable G) 0 + 8);
    [exact L1|rewrite Save; literal_op|apply later_slot; exact S1|]. intro L2.
  eapply save_word with (r := R12) (z := saveOffset (layoutTable G) 0 + 16);
    [exact L2|rewrite Save; literal_op|apply later_slot, later_slot; exact S2|]. intro L3.
  eapply save_word with (r := R13) (z := saveOffset (layoutTable G) 0 + 24);
    [exact L3|rewrite Save; literal_op|apply later_slot, later_slot, later_slot; exact S3|].
  exact Next.
Qed.

Lemma push_word b n Q d i width r :
  EnterImage b (dmem d) -> Encodes i width (pushOp r) ->
  Writable b (dmem d) (callSP d) ->
  (EnterImage b (dmem (callState d (regs d r))) ->
    prologueRun n Q (State (callState d (regs d r)) (prologuePC b (i + width)))) ->
  prologueRun (Datatypes.S n) Q (State d (prologuePC b i)).
Proof.
  intros Loaded Op [Owned Apart] Next. eapply prologue_step; [exact Loaded|exact Op|].
  cbn [pushOp interp readOp]. rewrite readReg64. apply writeMem_wp.
  split; [exact Owned|]. cbn [All]. apply Next. apply keep_enter; assumption.
Qed.
Lemma push_prefix b G sp d n Q :
  EnterImage b (dmem d) -> ProloguePlacement b G sp ->
  U (regs d RSP) = Z.of_nat sp -> (24 <= sp)%nat -> PushOwned d ->
  (EnterImage b (dmem (pushedState d)) ->
    prologueRun n Q (State (pushedState d) (prologuePC b 32))) ->
  prologueRun (3 + n) Q (State d (prologuePC b 28)).
Proof.
  intros Loaded Place SP Room [O0 [O1 O2]] Next.
  destruct (@push_coordinates d sp SP Room) as [A0 [A1 [A2 _]]].
  assert (Away : forall x, (sp - 24 <= x /\ x + 8 <= sp)%nat -> enterApart b (address x)).
  { intros x X i j I J. rewrite address_offset. apply Place; [exact I|right; lia]. }
  eapply push_word with (r := RBP) (width := 1%nat); [exact Loaded|literal_op| |].
  { split; [exact O0|rewrite A0; apply Away; lia]. }
  intro L1. change (EnterImage b (dmem (pushOne d))) in L1.
  change (prologueRun (2 + n) Q (State (pushOne d) (prologuePC b 29))).
  eapply push_word with (r := R14) (width := 2%nat); [exact L1|literal_op| |].
  { split; [|rewrite A1; apply Away; lia].
    eapply ownership_load; [apply store_ownership|exact O1]. }
  intro L2. change (EnterImage b (dmem (pushTwo d))) in L2.
  change (prologueRun (1 + n) Q (State (pushTwo d) (prologuePC b 31))).
  eapply push_word with (r := RDI) (width := 1%nat); [exact L2|literal_op| |exact Next].
  split; [|rewrite A2; apply Away; lia].
  eapply ownership_load; [apply store_ownership|].
  eapply ownership_load; [apply store_ownership|exact O2].
Qed.

Lemma switch_stack b t d top (Q : state -> Prop) :
  EnterImage b (dmem d) -> args t = 43008 ->
  load 8 (dmem d) (regs d RDI) = Some (U top) ->
  Q (State (setupState t d top) (prologuePC b 51)) ->
  prologueRun 5 Q (State d (prologuePC b 32)).
Proof.
  intros Loaded Args Top Next.
  eapply prologue_step with (op := moveOp RBP RSP) (width := 3%nat);
    [exact Loaded|literal_op|].
  cbn [moveOp interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply prologue_step with (op := moveOp R15 RDI) (width := 3%nat);
    [exact Loaded|literal_op|].
  cbn [moveOp interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply prologue_step with (op := moveOp R14 RSI) (width := 3%nat);
    [exact Loaded|literal_op|].
  cbn [moveOp interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply prologue_step with (op := Mov64 (Reg RSP) (RM (Mem (slot R15 0)))) (width := 3%nat);
    [exact Loaded|literal_op|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U top). split.
  - change (load 8 (dmem d) (W (U (regs d RDI) + 0 + 0)) = Some (U top)).
    rewrite !Z.add_0_r, W_U. exact Top.
  - rewrite W_U, writeReg64. cbn [All].
    eapply prologue_step with (op := Lea RSI (slot R15 (args t))) (width := 7%nat);
      [exact Loaded|rewrite Args; literal_op|exact Next].
Qed.

(** The table load follows from the original input and both intervening
    save-area frames. No stack-top value is assumed after the pushes. *)
Theorem actual_enter_setup b G sp target d (Q : state -> Prop) :
  EnterImage b (dmem d) -> ProloguePlacement b G sp -> LayoutOk G ->
  args (layoutTable G) = 43008 -> TrampolineInput G [] sp target d ->
  (EnterImage b (dmem (setupInput G 0 d)) ->
    Q (State (setupInput G 0 d) (prologuePC b 51))) ->
  prologueRun 12 Q (State d (enterPC b)).
Proof.
  intros Loaded Place Layout Args Input Next.
  assert (Start : prologuePC b 0 = enterPC b) by apply offset_zero.
  rewrite <- Start.
  eapply save_prefix with (n := 8%nat); [exact Loaded|exact Place|exact Args|exact Input|].
  intro Saved.
  eapply push_prefix with (n := 5%nat);
    [exact Saved|exact Place|exact (input_stack Input)|exact (input_stack_room Input)|
     exact (@input_saved_push_owned G 0 [] sp target d Input)|].
  intro Pushed.
  change (EnterImage b (dmem (savedPushed G 0 d))) in Pushed.
  change (prologueRun 5 Q (State (savedPushed G 0 d) (prologuePC b 32))).
  eapply switch_stack with (top := address (stackHigh G)); [exact Pushed|exact Args| |].
  - assert (Base : regs (savedPushed G 0 d) RDI = address (tableAddress G)).
    { rewrite saved_pushed_other by discriminate.
      rewrite <- (W_U (regs d RDI)), (input_table Input). reflexivity. }
    rewrite Base. exact (@input_push_top G 0 [] sp target d Layout (input_count Input) Input).
  - apply Next. rewrite setup_input_memory. exact Pushed.
Qed.

(** Zero parameters make the optional argument-load list empty. This
    establishes the existing compiler's Entered contract exactly at the
    fuel subtraction, with the incoming internal return address protected. *)
Theorem actual_enter_prologue b G fd sp target d m :
  PrologueFits b -> EnterImage b (dmem d) -> ProloguePlacement b G sp ->
  LayoutOk G -> args (layoutTable G) = 43008 -> AguaL.nparams fd = O ->
  TrampolineInput G [] sp target d -> MemRel G m (dmem d) ->
  prologueRun 12
    (fun s => pc s = prologuePC b 51 /\ U (pc s) = b + 1763525 /\
      machine s = setupInput G 0 d /\ EnterImage b (dmem (machine s)) /\
      Entered G fd [] sp d target m (machine s))
    (State d (enterPC b)).
Proof.
  intros Fits Loaded Place Layout Args Arity Input Memory.
  eapply actual_enter_setup; [exact Loaded|exact Place|exact Layout|exact Args|exact Input|].
  intro Image. cbn [pc machine]. split; [reflexivity|]. split.
  - rewrite prologue_unsigned by (try exact Fits; lia). lia.
  - split; [reflexivity|]. split; [exact Image|].
    destruct (@setup_input_preserves G 0 [] sp target d m Layout (input_count Input) Input Memory)
      as [Heap [Saves _]].
    destruct (@setup_input_values G 0 [] sp target d Input) as [BP [Table [Fuel [Stack _]]]].
    constructor; [exact Heap|exact Saves|exact BP|exact Table|exact Fuel|exact Stack|].
    unfold EntryArgsReady. rewrite Arity. intros [|j] r Impossible; discriminate.
Qed.
Print Assumptions actual_enter_setup.
Print Assumptions actual_enter_prologue.
End X64EnterPrologueBytes.
