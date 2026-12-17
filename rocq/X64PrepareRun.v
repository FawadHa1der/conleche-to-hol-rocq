(** A checked binding and call for the positive-counter branch. This
    callee has ten frame words, so it exceeds the bound used for
    builtin_prelude, front_run and intern_all_pins. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CodeOverlay X64ExecutionBound
  X64NumericExecution X64InternalExit X64InternalImage X64CheckerInternal X64CheckerLoopCall
  X64CheckerCallBytes X64RomPairFrame X64RomPairRun X64ReservedRun X64ReservedTrace
  X64FrontCallBytes X64FrontCallFrame X64FrontDecisionBytes X64FrontDecisionFrame X64FrontRun
  X64RomNamesHead X64ReservedSlots X64RomEqFrame X64MemoryFrames
  AguaLPhysicalFrame AguaLProtectedMemory AguaL AguaLCompileContext AguaLFunctionAllocation
  AguaLWFCalleeEntry AguaLNoCallFunctionComplete AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalReturn AguaLStatementPost AguaLStatementContract AguaLInlineRun AguaLAbiLayout
  AguaCheckerTable AguaCheckerSourceProgram AguaCheckerInlinedProgram AguaCheckerInlineProgram
  AguaCheckerInlinedPart041.
Import ListNotations X64FrontRun X64Words X64 X64Memory X64CodeOverlay X64ExecutionBound
  X64NumericExecution X64InternalExit X64InternalImage X64CheckerInternal X64CheckerLoopCall
  X64CheckerCallBytes X64RomPairFrame X64RomPairRun X64ReservedRun X64ReservedTrace
  X64FrontCallBytes X64FrontCallFrame X64FrontDecisionBytes X64FrontDecisionFrame
  X64RomNamesHead X64ReservedSlots X64RomEqFrame X64MemoryFrames
  AguaLPhysicalFrame AguaLProtectedMemory AguaLCompileContext AguaLFunctionAllocation
  AguaLWFCalleeEntry AguaLNoCallFunctionComplete AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalReturn AguaLStatementPost AguaLStatementContract AguaLInlineRun AguaLAbiLayout.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64PrepareRun.

Record PrepareBinding b f fd : Prop := {
  pb_lookup : AguaL.lookup AguaCheckerInlinedProgram f = Some fd;
  pb_label : checkerLabel b (functionLabel f) = preparePC b;
  pb_count : AguaL.nparams fd = 0%nat;
  pb_frame : functionFrame fd = 10%nat;
  pb_results : statementResults (AguaL.body fd) = 1%nat
}.

Lemma prepare_binding b : PrepareBinding b "prepare_prelude" AguaCheckerInlinedFn1325.
Proof.
  constructor.
  - reflexivity.
  - refine (indexed_pc "ca_f_prepare_prelude" 881253 b _ _).
    + vm_compute. reflexivity.
    + intro Eq. apply (f_equal U) in Eq. rewrite !U_W in Eq. discriminate.
  - reflexivity.
  - vm_compute. reflexivity.
  - reflexivity.
Qed.

Local Opaque checkerTable AguaCheckerInlinedProgram AguaCheckerSourceProgram
  abiFuelM secondDepth drive numericExecute load X64.store.

Lemma prepare_space G f fd u :
  functionFrame fd = 10%nat -> Distance G u = 1073741752 ->
  UncheckedSpace G (checkerContext G f fd) checkerStacks f fd u.
Proof. intros Frame Space _ _. unfold Distance in Space. rewrite Space, Frame. lia. Qed.

Theorem run_prepare b G f fd h u s :
  Setup b G -> PrepareBinding b f fd -> CallerAt b G (afterFront b) h u ->
  PrepareEntry b G h (machine u) s ->
  exists bound, forall bits, exists steps final rest,
    (steps <= bound)%nat /\
    drive numericExecute steps s bits = Some (final,rest) /\
    FrontExit b G f fd h s (afterPrepare b) final.
Proof.
  intros [Layout Size Table Apart Low High] [Lookup Label Arity Frame _] Before
    [_ PC Loaded Memory Bounds Space Base Return _ Burn _ _ _ _].
  assert (Depth : U (regs (machine s) R14) < Z.of_nat frontDepth).
  { pose proof (reserved_depth _ _ (fc_fuel _ _ _ _ _ Before) Burn) as Fit.
    unfold frontDepth. rewrite Nat2Z.inj_succ. lia. }
  assert (Short : (AguaL.nparams fd <= List.length argRegs)%nat)
    by (rewrite Arity; lia).
  pose proof (checker_loop_call b G f fd (machine s) (afterPrepare b) frontDepth [] h
    Low High Layout Table Lookup Loaded Apart Memory Base Bounds (eq_sym Arity) Short
    (reserved_incoming fd (machine u) (machine s) false Arity ltac:(discriminate))
    (prepare_space G f fd (machine s) Frame Space) Depth Return) as Run.
  rewrite Label, <- PC in Run. destruct s as [t pc0]. exact Run.
Qed.

Lemma restore_prepared b G h d s u i v :
  LayoutOk G -> FrameBounds G d 7 ->
  PrepareEntry b G h d s -> TPost G 0 (machine s) u ->
  regs u RSP = regs d RSP -> (i <= 7)%nat ->
  NameSlot (slotSaved d 1) i v -> NameSlot u i v.
Proof.
  intros Layout Bounds Entry Post SP I Read.
  change (load 8 (dmem (slotSaved d 1)) (offset (regs d RSP) (8*i)) = Some (U v)) in Read.
  unfold NameSlot. rewrite SP, <- Read. apply load_ext. intros k K. rewrite offset_add.
  pose (q := offset (regs d RSP) (8*i+k)).
  assert (Location : U q = U (regs d RSP) + Z.of_nat (8*i+k)).
  { unfold q, offset. rewrite U_W. apply Z.mod_small.
    pose proof (layout_stack_end Layout). pose proof (U_range (regs d RSP)).
    unfold FrameBounds, frameTop in Bounds. lia. }
  assert (Stack : InStack G (Z.to_nat (U q))).
  { unfold FrameBounds, frameTop in Bounds. unfold InStack. lia. }
  change (dmem u q = dmem (slotSaved d 1) q).
  transitivity (dmem (machine s) q).
  - apply (pres_outside (tp_memory Post)).
    unfold WritableAddress, Writable. intros [[Low High]|[Array|[Res|Global]]].
    + pose proof (tp_stack Post) as Top. rewrite SP in Top. lia.
    + exact (@layout_stack_array G Layout _ Stack Array).
    + exact (@layout_table_stack G Layout _ (result_in_table Res) Stack).
    + exact (@layout_table_stack G Layout _ (global_in_table Global) Stack).
  - exact (pe_above _ _ _ _ _ Entry q ltac:(lia)).
Qed.

Record PreparedLocals d u : Prop := {
  pl_sp : regs u RSP = regs d RSP;
  pl_fuel : U (regs u R14) <= U (regs d R14) - 1;
  pl_local : NameSlot u 1 (regs d RAX);
  pl_other : forall i v, (i <= 7)%nat -> i <> 1%nat -> NameSlot d i v -> NameSlot u i v
}.

Lemma restore_prepare b G h v s u :
  Setup b G -> CallerAt b G (afterFront b) h v ->
  PrepareEntry b G h (machine v) s -> TPost G 0 (machine s) u ->
  PreparedLocals (machine v) u.
Proof.
  intros [Layout Size _ _ _ _] Before Entry Post.
  pose proof (fc_space _ _ _ _ _ Before) as Space.
  pose proof (proj1 (check_frame G _ Size Space)) as Bounds.
  assert (SP : regs u RSP = regs (machine v) RSP).
  { pose proof (pe_space _ _ _ _ _ Entry) as Dist.
    rewrite <- (W_U (regs u RSP)), <- (W_U (regs (machine v) RSP)).
    f_equal. rewrite (restored_top _ _ _ Post). unfold Distance in Dist, Space. lia. }
  constructor.
  - exact SP.
  - rewrite <- (pe_burn _ _ _ _ _ Entry). exact (tp_fuel Post).
  - exact (restore_prepared _ _ _ _ _ _ 1 _ Layout Bounds Entry Post SP ltac:(lia)
      (name_slot_store (machine v) 1 (regs (machine v) RAX))).
  - intros i w I Diff Read.
    exact (restore_prepared _ _ _ _ _ _ i w Layout Bounds Entry Post SP I
      (decision_keeps _ i w I Diff Read)).
Qed.

Definition PrepareSuccess b G f h u s final vs m :=
  TPost G 0 (machine s) (machine final) /\
  frontInline f h = AguaL.Ok (vs,m) /\ frontOriginal f h = AguaL.Ok (vs,m) /\
  regs (machine final) RAX = hd (W 0) vs /\
  PreparedLocals (machine u) (machine final) /\ CallerAt b G (afterPrepare b) m final.

Lemma prepared_at b G h u s final m :
  Setup b G -> CallerAt b G (afterFront b) h u -> PrepareEntry b G h (machine u) s ->
  TPost G 0 (machine s) (machine final) -> pc final = afterPrepare b ->
  MemRel G m (dmem (machine final)) -> LoadedImage (checkerImage b) (dmem (machine final)) ->
  PreparedLocals (machine u) (machine final) /\ CallerAt b G (afterPrepare b) m final.
Proof.
  intros SetupOk Before Entry Post PC Memory Image.
  pose proof (restore_prepare _ _ _ _ _ _ SetupOk Before Entry Post) as Locals.
  split; [exact Locals|]. constructor.
  - exact PC.
  - exact Memory.
  - exact Image.
  - unfold Distance. rewrite (pl_sp _ _ Locals). exact (fc_space _ _ _ _ _ Before).
  - rewrite (tp_table Post). exact (pe_table _ _ _ _ _ Entry).
  - pose proof (pl_fuel _ _ Locals). pose proof (fc_fuel _ _ _ _ _ Before). lia.
Qed.

Theorem prepare_cases b G f fd h u s final :
  Setup b G -> PrepareBinding b f fd -> CallerAt b G (afterFront b) h u ->
  PrepareEntry b G h (machine u) s ->
  FrontExit b G f fd h s (afterPrepare b) final ->
  (exists vs m, PrepareSuccess b G f h u s final vs m) \/ FrontStopped b G f h s final.
Proof.
  intros SetupOk Binding Before Entry [Inline [Image _]].
  pose proof (checker_inlined_run_ref frontDepth f [] h) as Ref.
  change (RunRef (frontOriginal f h) (frontInline f h)) in Ref.
  change (InternalExit G (checkerContext G f fd) (machine s) (afterPrepare b)
    (W (b + 1763547)) (W (b + 1763554)) (exhaustedPC b) (frontInline f h) final) in Inline.
  destruct Inline as [[PC [Post [vs [m [Value [Mem Out]]]]]]|[Post Branch]].
  - left. exists vs,m. rewrite Value in Ref.
    split; [exact Post|]. split; [exact Value|]. split; [exact Ref|].
    split; [exact (reserved_rax G f fd vs (machine final) (pb_results _ _ _ Binding) Out)|].
    exact (prepared_at _ _ _ _ _ _ _ SetupOk Before Entry Post PC Mem Image).
  - right. split; [exact Post|].
    destruct Branch as [[PC [e [Value Plain]]]|[[PC Value]|PC]].
    + left. split; [exact PC|]. exists e. split; [exact Value|]. split; [|exact Plain].
      rewrite Value in Ref.
      destruct e; [exact (False_rect _ (proj1 Plain eq_refl))|exact Ref|exact Ref|exact Ref].
    + right. left. split; [exact PC|]. rewrite Value in Ref. exact (conj Value Ref).
    + right. right. exact PC.
Qed.
End X64PrepareRun.
