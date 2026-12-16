(** Ten actual instructions from the anonymous handle to rom_name + 148.
    RDI is recovered from the spill of the incoming cursor. RET reads
    the return word from the caller frame. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64CompilerBin
  X64CheckAPinStart X64RomNamesHead X64RomNameBytes X64InternNanonBytes
  X64InternNanonHead X64NanonResumeNumeric X64NanonPersistentCall
  X64NanonPushFrame X64NanonPushReturn X64NanonPushRun X64DriverNanonPush
  X64NanonEpilogueFrame X64NumericExecution X64ExecutionBound
  AguaL AguaLCompilerLeaf AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLStatementPost AguaLPhysicalFrame AguaLStackOwnership
  AguaLStackFrames AguaLCheckLoadedPresize AguaLCheckLoadedNanonPush
  AguaLCheckLoadedAnonymous AguaCheckerTable AguaCheckerSourceProgram
  AguaCheckerInlinedProgram.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64CompilerBin
  X64CheckAPinStart X64RomNamesHead X64RomNameBytes X64InternNanonBytes
  X64InternNanonHead X64NanonResumeNumeric X64NanonPersistentCall
  X64NanonPushFrame X64NanonPushReturn X64NanonPushRun X64DriverNanonPush
  X64NanonEpilogueFrame X64NumericExecution X64ExecutionBound
  AguaLCompilerLeaf AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLStatementPost AguaLPhysicalFrame AguaLStackOwnership
  AguaLStackFrames AguaLCheckLoadedPresize AguaLCheckLoadedNanonPush
  AguaLCheckLoadedAnonymous.
From ConLeche Require Import X64RomNameDispatch X64RomChildFrame X64RomChildBytes X64NanonEpilogue
  AguaLCheckLoadedChild AguaLCheckLoadedNames AguaCheckerInlinedData.
Import X64RomNameDispatch X64RomChildFrame X64RomChildBytes X64NanonEpilogue
  AguaLCheckLoadedChild AguaLCheckLoadedNames.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64RomChildReturn.
Local Opaque load checkerTable presized nanonPushed AguaCheckerInlinedProgram
  AguaCheckerSourceProgram AguaCheckerInlinedData0001.

Definition tested d := setFlags (setReg d RAX (W 4294967296))
  (subFlags (W 4294967296) (W 0) (sub (W 4294967296) (W 0))).
Definition incremented d := setReg (setFlags (setReg (tested d) RDI (W 1))
  (addFlags (W 1) (W 1) (W 2))) RDI (W 2).
Definition release112 d :=
  let sp := regs d RSP in
  setReg (setFlags d (addFlags (W 112) sp (add (W 112) sp))) RSP (add (W 112) sp).
Definition childData d := pop (release112 (setReg (incremented (spill d)) RAX (W 0))).
Definition childState b d := State (childData d) (afterParentCall b).

Lemma release112_sp d : regs (release112 d) RSP = offset (regs d RSP) 112.
Proof.
  change (add (W 112) (regs d RSP) = offset (regs d RSP) 112).
  rewrite add_comm. reflexivity.
Qed.

Lemma ten_steps b d :
  ChildImage b (dmem d) -> regs d RAX = W 0 ->
  (exists old, load 8 (dmem d) (offset (regs d RSP) 16) = Some old) ->
  let x := spill d in
  ChildImage b (dmem x) -> NameSlot x 0 (W 1) ->
  NameSlot x 2 (W 0) -> NameSlot x 14 (afterParentCall b) ->
  resume 10 (fun s => s = childState b d) (State d (afterAnonCall b)).
Proof.
  intros Image Zero Owned x Code Cursor Result Ret.
  eapply (child_step b _ _ d _ _ _ _ (op_79 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, Zero. cbn [writeRM]. rewrite pin_sp16.
  apply writeMem_wp. split; [exact Owned|].
  eapply (child_step b _ _ x _ _ _ _ (op_84 b)); [exact Code|].
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply (child_step b _ _ (setReg x RAX (W 4294967296)) _ _ _ _ (op_94 b)); [exact Code|].
  cbn [interp]. rewrite readReg64. cbn [readOp readRM].
  apply readMem_wp. exists (U (W 0)).
  split; [rewrite pin_sp16; exact Result|]. rewrite W_U. cbn [All].
  eapply (child_step b _ _ (tested x) _ _ _ _ (op_99 b)); [exact Code|].
  cbn [interp]. change (test CBE (status (tested x))) with false. cbn [All].
  eapply (child_step b _ _ (tested x) _ _ _ _ (op_105 b)); [exact Code|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (W 1)).
  split; [rewrite name_sp0; exact Cursor|]. rewrite W_U, writeReg64. cbn [All].
  eapply (child_step b _ _ (setReg (tested x) RDI (W 1)) _ _ _ _ (op_109 b)); [exact Code|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (child_step b _ _ (incremented x) _ _ _ _ (op_113 b)); [exact Code|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (W 0)).
  split; [rewrite pin_sp16; exact Result|]. rewrite W_U, writeReg64. cbn [All].
  pose (z := setReg (incremented x) RAX (W 0)).
  eapply (child_step b _ _ z _ _ _ _ (op_118 b)); [exact Code|].
  cbn [interp All].
  eapply (child_step b _ _ z _ _ _ _ (op_948 b)); [exact Code|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (child_step b _ _ (release112 z) _ _ _ _ (op_952 b)); [exact Code|].
  cbn [interp]. apply readMem_wp. exists (U (afterParentCall b)).
  split; [rewrite release112_sp; exact Ret|]. rewrite W_U. reflexivity.
Qed.

Record ChildResult b G input pins parent u : Prop := {
  cr_pc : pc u = afterParentCall b;
  cr_mem : MemRel G (nanonPushed input pins) (dmem (machine u));
  cr_sp : regs (machine u) RSP = add (regs (machine parent) RSP) (W 8);
  cr_unsigned : U (regs (machine u) RSP) = U (regs (machine parent) RSP) + 8;
  cr_table : U (regs (machine u) R15) = Z.of_nat (tableAddress G);
  cr_fuel : U (regs (machine u) R14) = 4611686018427366516;
  cr_vec : zmms (machine u) = zmms (machine parent);
  cr_keep : Kept G (machine parent) (machine u);
  cr_handle : regs (machine u) RAX = W 0;
  cr_cursor : regs (machine u) RDI = W 2;
  cr_inlined : forall k, oneName (Datatypes.S (Datatypes.S (Datatypes.S k))) (W 1)
    (presized input pins) = AguaL.Ok ([regs (machine u) RAX;regs (machine u) RDI],nanonPushed input pins);
  cr_original : forall k, AguaL.run AguaCheckerSourceProgram (Datatypes.S (Datatypes.S (Datatypes.S k)))
    "rom_name" [W 1] (presized input pins) =
    AguaL.Ok ([regs (machine u) RAX;regs (machine u) RDI],nanonPushed input pins)
}.

Theorem return_to_parent b G input pins extra parent t s :
  LayoutOk G -> layoutTable G = checkerTable -> ChildOffStack b G ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  FrameBounds G (machine parent) 0 -> Recursion b G input pins parent t ->
  AnonymousReturn b G input pins (machine t) s -> ChildImage b (dmem (machine s)) ->
  forall bits, exists u rest, drive numericExecute 10 s bits = Some (u,rest) /\
    ChildResult b G input pins parent u /\
    (forall q, ~ InStack G (Z.to_nat (U q)) -> dmem (machine u) q = dmem (machine s) q).
Proof.
  intros Layout Table Place Match Frame Call Anon Image bits.
  destruct (child_bounds b G input pins parent t s Frame Call Anon) as [Bounds Restored].
  destruct (child_spill b G input pins parent t s Layout Table Place Call Anon Bounds Image)
    as [Owned [Memory [Code [Cursor [Result [Ret Same]]]]]].
  pose proof (ten_steps b (machine s) Image (anon_zero _ _ _ _ _ _ Anon) Owned
    Code Cursor Result Ret) as Steps.
  assert (Run : resume 10 (fun u => u = childState b (machine s)) s).
  { rewrite <- (anon_pc _ _ _ _ _ _ Anon) in Steps. destruct s. exact Steps. }
  destruct (runs _ _ _ Run bits) as [u [rest [Exec Eq]]].
  change (u = childState b (machine s)) in Eq. subst u.
  exists (childState b (machine s)),rest. split; [exact Exec|]. split.
  - assert (Stack : regs (childData (machine s)) RSP = add (regs (machine parent) RSP) (W 8)).
    { change (add (add (W 112) (regs (machine s) RSP)) (W 8) =
        add (regs (machine parent) RSP) (W 8)).
      rewrite (add_comm (W 112)). assert (Advance : add (regs (machine s) RSP) (W 112) = regs (machine parent) RSP).
      { unfold add. change (U (W 112)) with 112. rewrite Restored. apply W_U. }
      now rewrite Advance. }
    constructor; cbn [machine pc].
    + reflexivity.
    + exact Memory.
    + exact Stack.
    + change (U (regs (childData (machine s)) RSP) = U (regs (machine parent) RSP) + 8).
      rewrite Stack, add_unsigned. change (U (W 8)) with 8. apply Z.mod_small.
      pose proof (layout_stack_end Layout). pose proof (U_range (regs (machine parent) RSP)).
      unfold FrameBounds,frameTop in Frame. lia.
    + exact (anon_table _ _ _ _ _ _ Anon).
    + exact (anon_fuel _ _ _ _ _ _ Anon).
    + exact (eq_trans (anon_vec _ _ _ _ _ _ Anon) (tc_vec _ _ _ _ _ _ _ _ Call)).
    + intros q Safe Arrays.
      assert (Allowed : ~ InStack G (Z.to_nat (U q)) \/ U (regs (machine t) RSP) <= U q).
      { pose proof (tc_distance _ _ _ _ _ _ _ _ Call).
        destruct Safe as [Off|Above]; [left; exact Off|right; lia]. }
      exact (eq_trans (Same q Safe) (eq_trans (anon_keep _ _ _ _ _ _ Anon q Allowed Arrays)
         (tc_keep _ _ _ _ _ _ _ _ Call q Safe))).
    + reflexivity.
    + reflexivity.
    + exact (fun k => child_inlined input pins extra k Match).
    + exact (fun k => child_original input pins extra k Match).
  - intros q Off. exact (Same q (or_introl Off)).
Qed.

End X64RomChildReturn.
