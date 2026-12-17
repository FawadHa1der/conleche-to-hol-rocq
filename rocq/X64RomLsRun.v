(** The inlined and source-level results of the same indexed execution
    of ca_f_intern_ls. Like the two traversal calls, this is a sibling at
    secondDepth. Physical fuel is decremented at the actual CALL site. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64CodeOverlay X64ExecutionBound
  X64NumericExecution X64AbiMemRelHidden X64InternalExit X64InternalImage
  X64CheckerInternal X64CheckerLoopCall X64CheckerCallBytes X64RomPairFrame
  X64RomPairRun X64RomLsBytes X64RomLsFrame
  AguaL AguaLCompileContext AguaLFunctionAllocation AguaLWFCalleeEntry
  AguaLNoCallFunctionComplete AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalReturn
  AguaLStatementPost AguaLStatementContract AguaLInlineRun AguaLAbiLayout AguaLAbiBinaryCode
  AguaCheckerTable AguaCheckerSourceProgram AguaCheckerInlinedProgram
  AguaCheckerInlineProgram AguaCheckerInlinedPart025.
Import ListNotations X64Words X64 X64CodeOverlay X64ExecutionBound
  X64NumericExecution X64AbiMemRelHidden X64InternalExit X64InternalImage
  X64CheckerInternal X64CheckerLoopCall X64CheckerCallBytes X64RomPairFrame
  X64RomPairRun X64RomLsBytes X64RomLsFrame
  AguaLCompileContext AguaLFunctionAllocation AguaLWFCalleeEntry
  AguaLNoCallFunctionComplete AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalReturn
  AguaLStatementPost AguaLStatementContract AguaLInlineRun AguaLAbiLayout AguaLAbiBinaryCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomLsRun.

Definition lsArgs := [W 0; W 0].
Lemma ls_lookup :
  AguaL.lookup AguaCheckerInlinedProgram "intern_ls" = Some AguaCheckerInlinedFn0821.
Proof. reflexivity. Qed.

Lemma ls_label b : checkerLabel b (functionLabel "intern_ls") = internLsPC b.
Proof.
  refine (indexed_pc "ca_f_intern_ls" 620989 b _ _).
  - vm_compute. reflexivity.
  - intro Eq. apply (f_equal U) in Eq. rewrite !U_W in Eq. discriminate.
Qed.

Lemma ls_frame : functionFrame AguaCheckerInlinedFn0821 = 15%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma ls_incoming d :
  regs d RDI = W 0 -> regs d R8 = W 0 ->
  IncomingABI AguaCheckerInlinedFn0821 lsArgs d.
Proof.
  intros Pointer Size. constructor.
  - change (forall j r, nth_error [RDI;R8] j = Some r ->
      regs d r = nth j lsArgs (W 0)).
    intros [|[|[|j]]] r Hit; cbn [nth_error] in Hit; try discriminate;
      injection Hit as Eq; subst r.
    + exact Pointer.
    + exact Size.
  - intro Longer. change (6 < 2)%nat in Longer. lia.
Qed.

Local Opaque checkerTable AguaCheckerInlinedProgram AguaCheckerSourceProgram abiFuelM.
Definition lsContext G := checkerContext G "intern_ls" AguaCheckerInlinedFn0821.
Lemma ls_stack G u :
  Distance G u = 1073741704 ->
  UncheckedSpace G (lsContext G) checkerStacks "intern_ls" AguaCheckerInlinedFn0821 u.
Proof.
  intros Space _ _. unfold Distance in Space. rewrite ls_frame, Space.
  change (120 <= 1073741704). lia.
Qed.

Lemma ls_depth b G h d s :
  U (regs d R14) <= 4611686018427366514 -> LsEntry b G h d s ->
  U (regs (machine s) R14) < Z.of_nat secondDepth.
Proof.
  intros Bound Entry. rewrite (ls_fuel _ _ _ _ _ Entry).
  unfold secondDepth. rewrite Nat2Z.inj_succ, abi_fuel_binary.
  change (U (regs d R14) - 1 < 4611686018427387903). lia.
Qed.

Definition lsInline h :=
  AguaL.run AguaCheckerInlinedProgram secondDepth "intern_ls" lsArgs h.
Definition lsOriginal h :=
  AguaL.run AguaCheckerSourceProgram (Datatypes.S secondDepth) "intern_ls" lsArgs h.
Definition LsExit b G h s final :=
  InlinedExit b G "intern_ls" AguaCheckerInlinedFn0821 (machine s)
    (afterLs b) secondDepth lsArgs h final /\
  CheckerExit b G "intern_ls" AguaCheckerInlinedFn0821 (machine s)
    (afterLs b) secondDepth lsArgs h final.

Theorem run_ls b G h d s :
  0 <= b -> 2633170 + b < wordModulus ->
  LayoutOk G -> layoutTable G = checkerTable -> LayoutApart (checkerImage b) G ->
  U (regs d R14) <= 4611686018427366514 -> LsEntry b G h d s ->
  exists bound, forall bits, exists steps final rest,
    (steps <= bound)%nat /\
    drive numericExecute steps s bits = Some (final,rest) /\
    LsExit b G h s final.
Proof.
  intros Low High Layout Table Apart Fuel Entry.
  pose proof (ls_depth b G h d s Fuel Entry) as Depth.
  destruct Entry as [_ PC Loaded Memory Bounds Space Base Return Pointer Size _ _ _ _ _ _].
  pose proof (checker_loop_call b G "intern_ls" AguaCheckerInlinedFn0821
    (machine s) (afterLs b) secondDepth lsArgs h Low High Layout Table ls_lookup
    Loaded Apart Memory Base Bounds eq_refl ltac:(change (2 <= 6)%nat; lia)
    (ls_incoming (machine s) Pointer Size) (ls_stack G (machine s) Space)
    Depth Return) as Run.
  rewrite ls_label, <- PC in Run. destruct s as [u p]. exact Run.
Qed.

Definition LsOutcome b G h s final :=
  let u := machine final in
  (pc final = afterLs b /\ TPost G 0 (machine s) u /\
    exists vs m, lsInline h = AguaL.Ok (vs,m) /\ lsOriginal h = AguaL.Ok (vs,m) /\
      MemRel G m (dmem u) /\ regs u RAX = hd (W 0) vs) \/
  (GPost G (frameTop (machine s) 0) (machine s) u /\
    ((pc final = W (b + 1763547) /\
       exists e, lsInline h = AguaL.Error e /\ lsOriginal h = AguaL.Error e /\ PlainError e) \/
     (pc final = W (b + 1763554) /\
       lsInline h = AguaL.Error (AguaL.Aborted (regs u RBX)) /\
       lsOriginal h = AguaL.Error (AguaL.Aborted (regs u RBX))) \/
     pc final = exhaustedPC b)).

Lemma ls_rax G vs u :
  ResultOut (lsContext G) vs u -> regs u RAX = hd (W 0) vs.
Proof.
  intros [_ Out].
  assert (One : (0 < resultCount (lsContext G))%nat).
  { change (0 < 1)%nat. lia. }
  specialize (Out O One). destruct vs; exact Out.
Qed.

Theorem ls_cases b G h s final :
  LsExit b G h s final -> LsOutcome b G h s final.
Proof.
  intros [Inline _].
  pose proof (checker_inlined_run_ref secondDepth "intern_ls" lsArgs h) as Ref.
  change (RunRef (lsOriginal h) (lsInline h)) in Ref.
  change (InternalExit G (lsContext G) (machine s) (afterLs b)
    (W (b + 1763547)) (W (b + 1763554)) (exhaustedPC b) (lsInline h) final) in Inline.
  destruct Inline as [[PC [Post [vs [m [Value [Mem Out]]]]]]|[Post Branch]].
  - left. split; [exact PC|]. split; [exact Post|]. exists vs,m.
    rewrite Value in Ref.
    exact (conj Value (conj Ref (conj Mem (ls_rax G vs (machine final) Out)))).
  - right. split; [exact Post|].
    destruct Branch as [[PC [e [Value Plain]]]|[[PC Value]|PC]].
    + left. split; [exact PC|]. exists e. split; [exact Value|]. split; [|exact Plain].
      rewrite Value in Ref.
      destruct e; [exact (False_rect _ (proj1 Plain eq_refl))|exact Ref|exact Ref|exact Ref].
    + right. left. split; [exact PC|]. rewrite Value in Ref. exact (conj Value Ref).
    + right. right. exact PC.
Qed.

End X64RomLsRun.
