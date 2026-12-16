(** main after allocating its frame.  The signed 32-bit argc test and
    the first actual CALL do not require a model of strncmp or any I/O. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Proofs X64CallHoare
  X64SetupStoreBytes X64NumericDecode X64NumericExecution X64ExecutionBound
  X64MainMoves X64ELFMapping X64OutputExecution X64OutputSteps X64OutputFrame
  X64OutputPaths X64CallerExecution AguaLPhysicalLayout.
Import ListNotations X64Words X64 X64Memory X64Proofs X64CallHoare
  X64SetupStoreBytes X64NumericDecode X64NumericExecution X64ExecutionBound
  X64MainMoves X64ELFMapping X64OutputExecution X64OutputSteps X64OutputFrame
  X64OutputPaths X64CallerExecution.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainArgv.

Definition saveArgv := [B 73; B 137; B 246].
Definition checkArgc := [B 131; B 255; B 2].
Definition jlUsage := [B 15; B 140; B 24; B 3; B 0; B 0].
Definition saveArgc := [B 137; B 253].
Definition firstArg := [B 77; B 139; B 126; B 8].
Definition optionPtr := [B 72; B 141; B 53; B 250; B 49; B 233; B 255].
Definition optionLen := [B 186; B 7; B 0; B 0; B 0].
Definition passArg := [B 76; B 137; B 255].
Definition cmpDisp := [B 121; B 81; B 17; B 0].
Definition argvText := saveArgv ++ checkArgc ++ jlUsage ++ saveArgc ++ firstArg ++
  optionPtr ++ optionLen ++ passArg ++ (B 232 :: cmpDisp).
Definition jobsText := [B 45; B 45; B 106; B 111; B 98; B 115; B 61; B 0].

Definition ArgvAt m b := BytesAt m (site b 1498273) argvText.
Definition JobsAt m b := BytesAt m (site b 3764) jobsText.

Lemma argv_size : Z.of_nat (List.length argvText) = 38.
Proof. reflexivity. Qed.

Lemma jobs_size : Z.of_nat (List.length jobsText) = 8.
Proof. reflexivity. Qed.

Lemma argv_loaded f b m :
  ImageAt f b m -> FileAt f 1494177 argvText -> FileAt f 3764 jobsText ->
  ArgvAt m b /\ JobsAt m b.
Proof.
  intros Image Code Text. split.
  - refine (to_bytes f b m 1498273 1494177 argvText Image Code _).
    intros i Bound. pose proof argv_size. unfold Offsets. lia.
  - refine (to_bytes f b m 3764 3764 jobsText Image Text _).
    intros i Bound. pose proof jobs_size. unfold Offsets. lia.
Qed.

Definition argc d := sign32 (lo32 (U (regs d RDI))).
Definition checked d :=
  setFlags (setReg d R14 (regs d RSI)) (cmpFlags32 (lo32 (U (regs d RDI))) (lo32 2)).
Definition savedCount d := setReg d RBP (W (lo32 (U (regs d RDI)))).
Definition compareArgs b d arg :=
  let loaded := setReg (savedCount d) R15 arg in
  let ptr := setReg loaded RSI (site b 3764) in
  setReg (setReg ptr RDX (W 7)) RDI arg.

Local Opaque W U.

Lemma usage_step b d bits :
  BytesAt (dmem d) (site b 1498279) jlUsage ->
  Step b 1498279 d bits (if test CL (status d) then 1499077 else 1498285) d bits.
Proof.
  intro Code. destruct (current_prefix 15 _ _ _ Code ltac:(cbn [jlUsage List.length]; lia))
    as [suffix Window].
  assert (Target : numericTarget (site b 1498279) (jlUsage ++ suffix) =
    add (offset (site b 1498279) 6) (W 792)) by reflexivity.
  assert (Decode : numericDecode (site b 1498279) (jlUsage ++ suffix) =
    Some (JumpIf CL EmptyString,6%nat)).
  { set (p := site b 1498279).
    change ((if X64Words.eqb (add (offset p 6) (W 792)) (add (offset p 6) (W 792))
      then Some (JumpIf CL EmptyString,6%nat) else None) = Some (JumpIf CL EmptyString,6%nat)).
    now rewrite X64Words.eqb_refl. }
  unfold Step. apply lift_step. unfold numericExecute. cbn [machine pc].
  rewrite Window, Decode, Target, (advance b 1498279 6 1498285 eq_refl),
    (relocate b 1498285 792 1499077 eq_refl).
  cbn [interp]. destruct (test CL (status d)); reflexivity.
Qed.

(** Even the argc < 2 path needs no argv read. The rest of the usage
    branch lies outside this interval. *)
Theorem argc_branch b d bits :
  ArgvAt (dmem d) b ->
  drive outputExecute 3 (State d (site b 1498273)) bits =
    Some (State (checked d) (site b (if argc d <? 2 then 1499077 else 1498285)),bits).
Proof.
  intro Code.
  pose proof (move64 b 1498273 1498276 d bits saveArgv R14 RSI eq_refl
    ltac:(intro; reflexivity) (subbytes _ b 1498273 argvText 0 saveArgv eq_refl Code)
    ltac:(cbn [saveArgv List.length]; lia)) as First.
  pose proof (extra_step b 1498276 1498279 (setReg d R14 (regs d RSI)) bits
    checkArgc (Cmp32 RDI 2) 3 (checked d) bits ltac:(cbn [checkArgc List.length]; lia)
    eq_refl ltac:(intro; reflexivity) ltac:(intro; reflexivity) eq_refl
    (subbytes _ b 1498273 argvText 3 checkArgc eq_refl Code)) as Compare.
  pose proof (usage_step b (checked d) bits
    (subbytes _ b 1498273 argvText 6 jlUsage eq_refl Code)) as Branch.
  assert (Signed : test CL (status (checked d)) = (argc d <? 2))
    by exact (signed_mode (regs d RDI)).
  rewrite Signed in Branch.
  refine (link _ _ _ _ _ _ _ 2 _ _ First _).
  refine (link _ _ _ _ _ _ _ 1 _ _ Compare _).
  exact (link _ _ _ _ _ _ _ 0 _ _ Branch eq_refl).
Qed.

Local Lemma rounded v :
  U (W (v mod 4294967296)) mod 4294967296 = v mod 4294967296.
Proof.
  rewrite U_W, Z.mod_mod_divide by (exists 4294967296; reflexivity).
  apply Z.mod_mod. lia.
Qed.

Lemma count_step b d bits :
  BytesAt (dmem d) (site b 1498285) saveArgc ->
  Step b 1498285 d bits 1498287 (savedCount d) bits.
Proof.
  intro Code. refine (regular_step b 1498285 1498287 d bits saveArgc (Mov32 (Reg RBP) (Reg RDI))
    2 _ _ _ eq_refl _ _ Code).
  - cbn [saveArgc List.length]. lia.
  - intro. reflexivity.
  - intro. cbn [interp readRM]. rewrite writeReg32_zero_extends.
    change (2 ^ (8 * Z.of_nat 4)) with 4294967296.
    rewrite rounded. reflexivity.
Qed.

Lemma arg_step b d bits arg :
  load 8 (dmem d) (offset (regs d R14) 8) = Some (U arg) ->
  BytesAt (dmem d) (site b 1498287) firstArg ->
  Step b 1498287 d bits 1498291 (setReg d R15 arg) bits.
Proof.
  intros Read Code. refine (regular_step b 1498287 1498291 d bits firstArg
    (Mov64 (Reg R15) (RM (Mem (Addr R14 None 8)))) 4 _ _
    ltac:(cbn [firstArg List.length]; lia) eq_refl ltac:(intro; reflexivity) _ Code).
  intro. cbn [interp readOp readRM]. unfold readMem.
  assert (At : addr d (Addr R14 None 8) = offset (regs d R14) 8).
  { unfold addr, offset. cbn [base displacement index]. now rewrite Z.add_0_r. }
  rewrite At, Read, W_U, writeReg64. reflexivity.
Qed.

Lemma compare_call b d arg bits :
  ArgvAt (dmem d) b ->
  load 8 (dmem d) (offset (regs d R14) 8) = Some (U arg) ->
  (exists v, load 8 (dmem d) (callSP d) = Some v) ->
  drive outputExecute 6 (State d (site b 1498285)) bits =
    Some (State (callState (compareArgs b d arg) (site b 1498311)) (site b 2633280),bits).
Proof.
  intros Code Read Slot.
  set (a := savedCount d).
  set (v := setReg a R15 arg).
  set (p := setReg v RSI (site b 3764)).
  set (n := setReg p RDX (W 7)).
  pose proof (count_step b d bits
    (subbytes _ b 1498273 argvText 12 saveArgc eq_refl Code)) as Save.
  pose proof (arg_step b a bits arg Read
    (subbytes _ b 1498273 argvText 14 firstArg eq_refl Code)) as Load.
  pose proof (lea_step b 1498291 1498298 v bits optionPtr RSI (-1494534) 3764
    ltac:(cbn [optionPtr List.length]; lia) eq_refl eq_refl
    ltac:(intro; reflexivity) ltac:(intro; reflexivity)
    (subbytes _ b 1498273 argvText 18 optionPtr eq_refl Code)) as Ptr.
  pose proof (extra_step b 1498298 1498303 p bits optionLen (Imm32 RDX 7) 5 n bits
    ltac:(cbn [optionLen List.length]; lia) eq_refl ltac:(intro; reflexivity)
    ltac:(intro; reflexivity) eq_refl
    (subbytes _ b 1498273 argvText 25 optionLen eq_refl Code)) as Len.
  pose proof (move64 b 1498303 1498306 n bits passArg RDI R15 eq_refl
    ltac:(intro; reflexivity) (subbytes _ b 1498273 argvText 30 passArg eq_refl Code)
    ltac:(cbn [passArg List.length]; lia)) as Pass.
  pose proof (direct_call b 1498306 1498311 2633280 1134969 (compareArgs b d arg) bits
    cmpDisp eq_refl eq_refl eq_refl eq_refl Slot
    (subbytes _ b 1498273 argvText 33 (B 232 :: cmpDisp) eq_refl Code)) as Call.
  refine (link _ _ _ _ _ _ _ 5 _ _ Save _).
  refine (link _ _ _ _ _ _ _ 4 _ _ Load _).
  refine (link _ _ _ _ _ _ _ 3 _ _ Ptr _).
  refine (link _ _ _ _ _ _ _ 2 _ _ Len _).
  refine (link _ _ _ _ _ _ _ 1 _ _ Pass _).
  exact (link _ _ _ _ _ _ _ 0 _ _ Call eq_refl).
Qed.

(** The resulting state is precisely the CALL state, including the
    instruction following the call as a stored return address. *)
Theorem request b d arg bits :
  ArgvAt (dmem d) b -> 2 <= argc d ->
  load 8 (dmem d) (offset (regs d RSI) 8) = Some (U arg) ->
  (exists v, load 8 (dmem d) (callSP d) = Some v) ->
  drive callerExecute 9 (State d (site b 1498273)) bits =
    Some (State (callState (compareArgs b (checked d) arg) (site b 1498311))
      (site b 2633280),bits).
Proof.
  intros Code Count Read Slot.
  pose proof (argc_branch b d bits Code) as Branch.
  rewrite (proj2 (Z.ltb_ge _ _) Count) in Branch.
  apply lift_output.
  exact (X64MainMoves.drive_more _ 3 6 _ _ _ _ _ _ Branch
    (compare_call b (checked d) arg bits Code Read Slot)).
Qed.

(** The executable frame and the option bytes stay live after the push
    when the call slot lies above the loaded image. *)
Corollary file_request f b sp d arg bits :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+8) < wordModulus ->
  ImageAt f b (dmem d) -> FileAt f 1494177 argvText -> FileAt f 3764 jobsText ->
  2 <= argc d -> load 8 (dmem d) (offset (regs d RSI) 8) = Some (U arg) ->
  callSP d = AguaLPhysicalLayout.address sp ->
  (exists v, load 8 (dmem d) (AguaLPhysicalLayout.address sp) = Some v) ->
  exists out,
    drive callerExecute 9 (State d (site b 1498273)) bits =
      Some (State out (site b 2633280),bits) /\
    out = callState (compareArgs b (checked d) arg) (site b 1498311) /\
    regs out RDI = arg /\ regs out RSI = site b 3764 /\ regs out RDX = W 7 /\
    regs out R14 = regs d RSI /\ regs out R15 = arg /\
    regs out RBP = W (lo32 (U (regs d RDI))) /\
    regs out RSP = AguaLPhysicalLayout.address sp /\
    load 8 (dmem out) (regs out RSP) = Some (U (site b 1498311)) /\
    ImageAt f b (dmem out) /\ JobsAt (dmem out) b.
Proof.
  intros Low High Fit Image Code Text Count Arg SP Slot.
  destruct (argv_loaded f b _ Image Code Text) as [At _].
  set (out := callState (compareArgs b (checked d) arg) (site b 1498311)).
  exists out. split.
  - apply (request b d arg bits At Count Arg). rewrite SP. exact Slot.
  - assert (Keep : ImageAt f b (dmem out)).
    { change (ImageAt f b (store 8 (dmem d) (callSP d) (U (site b 1498311)))).
      rewrite SP. exact (keep_store f b _ sp _ Low High Fit Image). }
    split; [reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [exact SP|]. split; [apply call_return_word|].
    exact (conj Keep (proj2 (argv_loaded f b _ Keep Code Text))).
Qed.

End X64MainArgv.
Print Assumptions X64MainArgv.argc_branch X64MainArgv.request X64MainArgv.file_request.
