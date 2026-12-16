(** Six more instructions from ca_f_nanon_push's RET through the
    ca_f_intern_nanon RET. The caller PC comes from the physical stack.
    Relate the actual RAX and post-memory to both staged programs. *)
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
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64NanonEpilogue.
Local Opaque load checkerTable presized nanonPushed AguaCheckerInlinedProgram
  AguaCheckerSourceProgram.

Lemma decoded_274 b : Decoded b 274 5 (Mov64 (Mem (slot RSP 24)) (RM (Reg RAX))).
Proof. reflexivity. Qed.
Lemma decoded_279 b : Decoded b 279 7 (Mov64 (Reg RAX) (Imm 0)).
Proof. reflexivity. Qed.
Lemma decoded_286 b : Decoded b 286 5 (Bin Add (Reg RAX) (RM (Mem (slot RSP 24)))).
Proof. reflexivity. Qed.
Lemma decoded_291 b : Decoded b 291 2 (Jump ".Lca_intern_nanon_0R").
Proof.
  change ((if X64Words.eqb (add (offset (internNanonOffset b 291) 2) (W 7))
      (internNanonOffset b 300) then Some (Jump ".Lca_intern_nanon_0R",2%nat) else None) =
    Some (Jump ".Lca_intern_nanon_0R",2%nat)).
  assert (Hit : add (offset (internNanonOffset b 291) 2) (W 7) = internNanonOffset b 300).
  { rewrite relative_address, intern_nanon_address. f_equal. lia. }
  rewrite Hit, X64Words.eqb_refl. reflexivity.
Qed.
Lemma decoded_300 b : Decoded b 300 4 (Bin Add (Reg RSP) (Imm 48)).
Proof. reflexivity. Qed.
Lemma decoded_304 b : Decoded b 304 1 Ret.
Proof. reflexivity. Qed.

Definition reload d :=
  setReg (setFlags (setReg d RAX (W 0)) (addFlags (W 0) (W 0) (W 0))) RAX (W 0).
Definition release48 d :=
  let sp := regs d RSP in
  setReg (setFlags d (addFlags (W 48) sp (add (W 48) sp))) RSP (add (W 48) sp).
Definition finalData d := pop (release48 (reload (pinWrite d 24 (W 0)))).
Definition finalState b d := State (finalData d) (afterAnonCall b).

Lemma release48_sp d : regs (release48 d) RSP = offset (regs d RSP) 48.
Proof.
  change (add (W 48) (regs d RSP) = offset (regs d RSP) 48).
  rewrite add_comm. reflexivity.
Qed.

Lemma six_steps b d :
  InternNanonImage b (dmem d) -> regs d RAX = W 0 ->
  (exists old, load 8 (dmem d) (offset (regs d RSP) 24) = Some old) ->
  let x := pinWrite d 24 (W 0) in
  InternNanonImage b (dmem x) -> NameSlot x 3 (W 0) ->
  NameSlot x 6 (afterAnonCall b) ->
  resume 6 (fun s => s = finalState b d) (State d (internNanonOffset b 274)).
Proof.
  intros Image Zero Owned x Code Saved Ret.
  eapply (resume_step b _ _ d _ _ _ (intern_nanon_op_274 b) (decoded_274 b));
    [exact Image|].
  cbn [interp readOp]. rewrite readReg64, Zero. cbn [writeRM]. rewrite name_sp24.
  apply writeMem_wp. split; [exact Owned|].
  eapply (resume_step b _ _ x _ _ _ (intern_nanon_op_279 b) (decoded_279 b));
    [exact Code|].
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  pose (y := setReg x RAX (W 0)).
  eapply (resume_step b _ _ y _ _ _ (intern_nanon_op_286 b) (decoded_286 b));
    [exact Code|].
  cbn [interp readOp]. unfold readRM at 1. apply readMem_wp. exists (U (W 0)).
  split; [rewrite name_sp24; exact Saved|].
  rewrite W_U, readReg64, writeReg64. cbn [All].
  pose (z := reload x).
  eapply (resume_step b _ _ z _ _ _ (intern_nanon_op_291 b) (decoded_291 b));
    [exact Code|].
  cbn [interp All].
  eapply (resume_step b _ _ z _ _ _ (intern_nanon_op_300 b) (decoded_300 b));
    [exact Code|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (resume_step b _ _ (release48 z) _ _ _ (intern_nanon_op_304 b) (decoded_304 b));
    [exact Code|].
  cbn [interp]. apply readMem_wp. exists (U (afterAnonCall b)).
  split; [rewrite release48_sp; exact Ret|]. rewrite W_U. reflexivity.
Qed.

Record AnonymousReturn b G input pins origin s : Prop := {
  anon_pc : pc s = afterAnonCall b;
  anon_mem : MemRel G (nanonPushed input pins) (dmem (machine s));
  anon_sp : regs (machine s) RSP = add (regs origin RSP) (W 8);
  anon_unsigned : U (regs (machine s) RSP) = U (regs origin RSP) + 8;
  anon_table : U (regs (machine s) R15) = Z.of_nat (tableAddress G);
  anon_fuel : U (regs (machine s) R14) = 4611686018427366516;
  anon_vec : zmms (machine s) = zmms origin;
  anon_keep : Kept G origin (machine s);
  anon_zero : regs (machine s) RAX = W 0;
  anon_inlined : forall k,
    AguaL.run AguaCheckerInlinedProgram (Datatypes.S (Datatypes.S k))
      "intern_nanon" [] (presized input pins) =
    AguaL.Ok ([regs (machine s) RAX],nanonPushed input pins);
  anon_original : forall k,
    AguaL.run AguaCheckerSourceProgram (Datatypes.S (Datatypes.S k))
      "intern_nanon" [] (presized input pins) =
    AguaL.Ok ([regs (machine s) RAX],nanonPushed input pins)
}.

Lemma returned b G input pins origin d :
  LayoutOk G -> Epilogue b G input pins origin (pinWrite d 24 (W 0)) ->
  AnonymousReturn b G input pins origin (finalState b d).
Proof.
  intros Layout [Memory Bounds Space SP Base Fuel Vec Keep Code Ret Zero].
  assert (Stack : regs (machine (finalState b d)) RSP = add (regs origin RSP) (W 8)).
  { change (add (add (W 48) (regs (pinWrite d 24 (W 0)) RSP)) (W 8) =
      add (regs origin RSP) (W 8)).
    rewrite SP, (add_comm (W 48)), sub_add_restore. reflexivity. }
  constructor.
  - reflexivity.
  - exact Memory.
  - exact Stack.
  - rewrite Stack, add_unsigned. change (U (W 8)) with 8.
    apply Z.mod_small. pose proof (layout_stack_end Layout).
    unfold FrameBounds, frameTop in Bounds. rewrite SP, subtract_small in Bounds by lia. lia.
  - exact Base.
  - exact Fuel.
  - exact Vec.
  - exact Keep.
  - reflexivity.
  - exact (anonymous_inlined input pins).
  - exact (anonymous_original input pins).
Qed.

Theorem push_to_anonymous b G input pins origin z t :
  LayoutOk G -> layoutTable G = checkerTable -> InternPlaced b G ->
  FirstPush b G input pins origin z -> PushResult b G input pins z t ->
  forall bits, exists s rest, drive numericExecute 6 t bits = Some (s,rest) /\
    AnonymousReturn b G input pins origin s /\
    (forall q, ~ InStack G (Z.to_nat (U q)) -> dmem (machine s) q = dmem (machine t) q).
Proof.
  intros Layout Table Place Entry Result bits.
  pose proof (result_state _ _ _ _ _ _ Result) as Pushed.
  pose proof (recover b G input pins origin z t Layout Table Place
    (push_entry _ _ _ _ _ _ Entry) Pushed) as Before.
  assert (Off : InternNanonOffStack b G).
  { intros i I. exact (proj1 (Place i I)). }
  destruct (spill_result b G input pins origin (machine t) Layout Off Before)
    as [Owned [After [Saved Same]]].
  pose proof (six_steps b (machine t) (ep_image _ _ _ _ _ _ Before)
    (ep_zero _ _ _ _ _ _ Before) Owned (ep_image _ _ _ _ _ _ After)
    Saved (ep_ret _ _ _ _ _ _ After)) as Steps.
  assert (Run : resume 6 (fun s => s = finalState b (machine t)) t).
  { rewrite <- (out_pc _ _ _ _ _ _ Pushed) in Steps. destruct t. exact Steps. }
  destruct (runs _ _ _ Run bits) as [s [rest [Exec Eq]]].
  change (s = finalState b (machine t)) in Eq. subst s.
  exists (finalState b (machine t)), rest.
  exact (conj Exec (conj (returned b G input pins origin (machine t) Layout After) Same)).
Qed.

End X64NanonEpilogue.
