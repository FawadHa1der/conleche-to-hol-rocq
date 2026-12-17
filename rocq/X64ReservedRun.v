(** One actual internal call from the checked nullary and unary sites.
    The source siblings all run at secondDepth. Their physical R14
    counters are obtained from the preceding actual execution. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64CodeOverlay X64ExecutionBound
  X64NumericExecution X64AbiMemRelHidden X64InternalExit X64InternalImage
  X64CheckerInternal X64CheckerLoopCall X64CheckerCallBytes X64RomPairFrame
  X64RomPairRun X64ReservedEntry AguaL AguaLCompileContext AguaLFunctionAllocation
  AguaLWFCalleeEntry AguaLNoCallFunctionComplete AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalReturn AguaLStatementPost AguaLStatementContract AguaLInlineRun
  AguaLAbiLayout AguaLAbiBinaryCode AguaCheckerTable AguaCheckerSourceProgram
  AguaCheckerInlinedProgram AguaCheckerInlineProgram.
Import ListNotations X64Words X64 X64CodeOverlay X64ExecutionBound
  X64NumericExecution X64AbiMemRelHidden X64InternalExit X64InternalImage
  X64CheckerInternal X64CheckerLoopCall X64CheckerCallBytes X64RomPairFrame
  X64RomPairRun X64ReservedEntry AguaLCompileContext AguaLFunctionAllocation
  AguaLWFCalleeEntry AguaLNoCallFunctionComplete AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalReturn AguaLStatementPost AguaLStatementContract AguaLInlineRun
  AguaLAbiLayout AguaLAbiBinaryCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64ReservedRun.
Local Opaque checkerTable AguaCheckerInlinedProgram AguaCheckerSourceProgram abiFuelM.

Definition reservedArgs (reload : bool) d := if reload then [regs d RAX] else [].
Definition reservedArity (reload : bool) := if reload then 1%nat else 0%nat.

Lemma reserved_incoming fd d t reload :
  AguaL.nparams fd = reservedArity reload ->
  (reload = true -> regs t RDI = regs d RAX) ->
  IncomingABI fd (reservedArgs reload d) t.
Proof.
  intros Count Arg. constructor.
  - rewrite Count. destruct reload.
    + change (forall j r, nth_error [RDI] j = Some r ->
        regs t r = nth j [regs d RAX] (W 0)).
      intros [|[|j]] r Hit; cbn [nth_error] in Hit; try discriminate.
      injection Hit as Eq. subst r. exact (Arg eq_refl).
    + change (forall j r, nth_error (@nil reg) j = Some r ->
        regs t r = nth j [] (W 0)).
      intros [|j] r Hit; discriminate.
  - intro Longer. rewrite Count in Longer.
    destruct reload; cbn [reservedArity argRegs List.length] in Longer; lia.
Qed.

Lemma reserved_space G f fd u :
  (functionFrame fd <= 7)%nat -> Distance G u = 1073741704 ->
  UncheckedSpace G (checkerContext G f fd) checkerStacks f fd u.
Proof. intros Frame Space _ _. unfold Distance in Space. rewrite Space. lia. Qed.

Lemma reserved_depth d t :
  U (regs d R14) <= 4611686018427366514 -> U (regs t R14) = U (regs d R14) - 1 ->
  U (regs t R14) < Z.of_nat secondDepth.
Proof.
  intros Bound Burn. rewrite Burn. unfold secondDepth.
  rewrite Nat2Z.inj_succ, abi_fuel_binary.
  change (U (regs d R14) - 1 < 4611686018427387903). lia.
Qed.

Definition reservedInline f args h := AguaL.run AguaCheckerInlinedProgram secondDepth f args h.
Definition reservedOriginal f args h :=
  AguaL.run AguaCheckerSourceProgram (Datatypes.S secondDepth) f args h.
Definition ReservedExit b G f fd args h s ret final :=
  InlinedExit b G f fd (machine s) ret secondDepth args h final /\
  CheckerExit b G f fd (machine s) ret secondDepth args h final.

Theorem run_reserved_internal b G f fd h j reload dest ret d s :
  AguaL.lookup AguaCheckerInlinedProgram f = Some fd ->
  checkerLabel b (functionLabel f) = dest ->
  AguaL.nparams fd = reservedArity reload -> (functionFrame fd <= 7)%nat ->
  0 <= b -> 2633170 + b < wordModulus ->
  LayoutOk G -> layoutTable G = checkerTable -> LayoutApart (checkerImage b) G ->
  U (regs d R14) <= 4611686018427366514 -> ReservedEntry b G h j reload dest ret d s ->
  exists bound, forall bits, exists steps final rest,
    (steps <= bound)%nat /\
    drive numericExecute steps s bits = Some (final,rest) /\
    ReservedExit b G f fd (reservedArgs reload d) h s ret final.
Proof.
  intros Lookup Label Arity Frame Low High Layout Table Apart Fuel Entry.
  destruct Entry as [_ PC Loaded Memory Bounds Space Base Return _ Arg _ Burn _ _ _ _].
  assert (Len : List.length (reservedArgs reload d) = AguaL.nparams fd).
  { rewrite Arity. destruct reload; reflexivity. }
  assert (Short : (AguaL.nparams fd <= List.length argRegs)%nat).
  { rewrite Arity. destruct reload; cbn [reservedArity argRegs List.length]; lia. }
  pose proof (checker_loop_call b G f fd (machine s) ret secondDepth (reservedArgs reload d) h
    Low High Layout Table Lookup Loaded Apart Memory Base Bounds Len Short
    (reserved_incoming fd d (machine s) reload Arity Arg)
    (reserved_space G f fd (machine s) Frame Space)
    (reserved_depth d (machine s) Fuel Burn) Return) as Run.
  rewrite Label, <- PC in Run. destruct s as [u p]. exact Run.
Qed.

Definition ReservedOutcome b G f args h s ret final :=
  let u := machine final in
  (pc final = ret /\ TPost G 0 (machine s) u /\
    exists vs m, reservedInline f args h = AguaL.Ok (vs,m) /\
      reservedOriginal f args h = AguaL.Ok (vs,m) /\
      MemRel G m (dmem u) /\ regs u RAX = hd (W 0) vs) \/
  (GPost G (frameTop (machine s) 0) (machine s) u /\
    ((pc final = W (b + 1763547) /\
       exists e, reservedInline f args h = AguaL.Error e /\
         reservedOriginal f args h = AguaL.Error e /\ PlainError e) \/
     (pc final = W (b + 1763554) /\
       reservedInline f args h = AguaL.Error (AguaL.Aborted (regs u RBX)) /\
       reservedOriginal f args h = AguaL.Error (AguaL.Aborted (regs u RBX))) \/
     pc final = exhaustedPC b)).

Lemma reserved_rax G f fd vs u :
  statementResults (AguaL.body fd) = 1%nat ->
  ResultOut (checkerContext G f fd) vs u -> regs u RAX = hd (W 0) vs.
Proof.
  intros Count [_ Out].
  assert (One : (0 < resultCount (checkerContext G f fd))%nat).
  { change (0 < statementResults (AguaL.body fd))%nat. lia. }
  specialize (Out O One). destruct vs; exact Out.
Qed.

Theorem reserved_cases b G f fd args h s ret final :
  statementResults (AguaL.body fd) = 1%nat ->
  ReservedExit b G f fd args h s ret final -> ReservedOutcome b G f args h s ret final.
Proof.
  intros Count [Inline _].
  pose proof (checker_inlined_run_ref secondDepth f args h) as Ref.
  change (RunRef (reservedOriginal f args h) (reservedInline f args h)) in Ref.
  change (InternalExit G (checkerContext G f fd) (machine s) ret
    (W (b + 1763547)) (W (b + 1763554)) (exhaustedPC b) (reservedInline f args h) final) in Inline.
  destruct Inline as [[PC [Post [vs [m [Value [Mem Out]]]]]]|[Post Branch]].
  - left. split; [exact PC|]. split; [exact Post|]. exists vs,m.
    rewrite Value in Ref.
    exact (conj Value (conj Ref (conj Mem (reserved_rax G f fd vs (machine final) Count Out)))).
  - right. split; [exact Post|].
    destruct Branch as [[PC [e [Value Plain]]]|[[PC Value]|PC]].
    + left. split; [exact PC|]. exists e. split; [exact Value|]. split; [|exact Plain].
      rewrite Value in Ref.
      destruct e; [exact (False_rect _ (proj1 Plain eq_refl))|exact Ref|exact Ref|exact Ref].
    + right. left. split; [exact PC|]. rewrite Value in Ref. exact (conj Value Ref).
    + right. right. exact PC.
Qed.

End X64ReservedRun.
