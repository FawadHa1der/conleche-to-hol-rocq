(** Loop-aware compiler simulation for check_a siblings with explicit
    nonempty argument lists and a single result register. Source depth
    agrees with the nullary siblings while hardware fuel decreases. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CodeOverlay X64ExecutionBound
  X64NumericExecution X64InternalExit X64InternalImage X64CheckerInternal X64CheckerLoopCall
  X64CheckerCallBytes X64RomPairFrame X64RomPairRun X64ReservedRun X64ReservedTrace
  X64FrontCallBytes X64FrontCallFrame X64FrontRun X64CheckASibling AguaL AguaLCompileContext AguaLFunctionAllocation
  AguaLWFCalleeEntry AguaLNoCallFunctionComplete AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalReturn AguaLStatementPost AguaLStatementContract AguaLInlineRun AguaLAbiLayout
  AguaCheckerTable AguaCheckerSourceProgram AguaCheckerInlinedProgram AguaCheckerInlineProgram.
Import ListNotations X64Words X64 X64Memory X64CodeOverlay X64ExecutionBound
  X64NumericExecution X64InternalExit X64InternalImage X64CheckerInternal X64CheckerLoopCall
  X64CheckerCallBytes X64RomPairFrame X64RomPairRun X64ReservedRun X64ReservedTrace
  X64FrontCallBytes X64FrontCallFrame X64FrontRun X64CheckASibling AguaLCompileContext AguaLFunctionAllocation
  AguaLWFCalleeEntry AguaLNoCallFunctionComplete AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalReturn AguaLStatementPost AguaLStatementContract AguaLInlineRun AguaLAbiLayout.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64CheckASiblingRun.

Record SiblingBinding b f fd dest (arity:nat) : Prop := {
  sb_lookup : AguaL.lookup AguaCheckerInlinedProgram f = Some fd;
  sb_label : checkerLabel b (functionLabel f) = dest;
  sb_count : AguaL.nparams fd = arity;
  sb_short : (arity <= List.length argRegs)%nat;
  sb_frame : (functionFrame fd <= 10)%nat;
  sb_results : statementResults (AguaL.body fd) = 1%nat
}.

Local Opaque checkerTable AguaCheckerInlinedProgram AguaCheckerSourceProgram
  abiFuelM secondDepth drive numericExecute.

Definition siblingInline f args h := AguaL.run AguaCheckerInlinedProgram frontDepth f args h.
Definition siblingOriginal f args h :=
  AguaL.run AguaCheckerSourceProgram (Datatypes.S frontDepth) f args h.
Definition SiblingExit b G f fd args h s ret final :=
  InlinedExit b G f fd (machine s) ret frontDepth args h final /\
  CheckerExit b G f fd (machine s) ret frontDepth args h final.

Lemma sibling_space G f fd u :
  (functionFrame fd <= 10)%nat -> Distance G u = 1073741752 ->
  UncheckedSpace G (checkerContext G f fd) checkerStacks f fd u.
Proof. intros Frame Space _ _. unfold Distance in Space. rewrite Space. lia. Qed.

Theorem run_sibling b G p f fd args h dest ret u s :
  Setup b G -> SiblingBinding b f fd dest (List.length args) -> CallerAt b G p h u ->
  SiblingEntry b G h dest ret (machine u) s -> IncomingABI fd args (machine s) ->
  exists bound, forall bits, exists steps final rest,
    (steps <= bound)%nat /\
    drive numericExecute steps s bits = Some (final,rest) /\
    SiblingExit b G f fd args h s ret final.
Proof.
  intros [Layout Size Table Apart Low High] [Lookup Label Arity Short Frame _] Before
    [_ PC Loaded Memory Bounds Space Base Return _ Burn _ _ _ _] Args.
  assert (Depth : U (regs (machine s) R14) < Z.of_nat frontDepth).
  { pose proof (reserved_depth _ _ (fc_fuel _ _ _ _ _ Before) Burn) as Fit.
    unfold frontDepth. rewrite Nat2Z.inj_succ. lia. }
  rewrite <- Arity in Short.
  pose proof (checker_loop_call b G f fd (machine s) ret frontDepth args h
    Low High Layout Table Lookup Loaded Apart Memory Base Bounds (eq_sym Arity) Short Args
    (sibling_space G f fd (machine s) Frame Space) Depth Return) as Run.
  rewrite Label, <- PC in Run. destruct s as [t pc0]. exact Run.
Qed.

Definition SiblingStopped b G f args h s final :=
  GPost G (frameTop (machine s) 0) (machine s) (machine final) /\
  ((pc final = W (b + 1763547) /\
     exists e, siblingInline f args h = AguaL.Error e /\
       siblingOriginal f args h = AguaL.Error e /\ PlainError e) \/
   (pc final = W (b + 1763554) /\
     siblingInline f args h = AguaL.Error (AguaL.Aborted (regs (machine final) RBX)) /\
     siblingOriginal f args h = AguaL.Error (AguaL.Aborted (regs (machine final) RBX))) \/
   pc final = exhaustedPC b).

Definition SiblingSuccess b G f args h u s ret final vs m :=
  TPost G 0 (machine s) (machine final) /\
  siblingInline f args h = AguaL.Ok (vs,m) /\ siblingOriginal f args h = AguaL.Ok (vs,m) /\
  regs (machine final) RAX = hd (W 0) vs /\
  SiblingLocals (machine u) (machine final) /\ CallerAt b G ret m final.

Lemma sibling_at b G p h dest ret u s final m :
  Setup b G -> CallerAt b G p h u -> SiblingEntry b G h dest ret (machine u) s ->
  TPost G 0 (machine s) (machine final) -> pc final = ret ->
  MemRel G m (dmem (machine final)) -> LoadedImage (checkerImage b) (dmem (machine final)) ->
  SiblingLocals (machine u) (machine final) /\ CallerAt b G ret m final.
Proof.
  intros SetupOk Before Entry Post PC Memory Image.
  pose proof (sibling_restored _ _ _ _ _ _ _ _ _ SetupOk Before Entry Post) as Locals.
  split; [exact Locals|]. constructor.
  - exact PC.
  - exact Memory.
  - exact Image.
  - unfold Distance. rewrite (sl_stack _ _ Locals). exact (fc_space _ _ _ _ _ Before).
  - rewrite (tp_table Post). exact (se_table _ _ _ _ _ _ _ Entry).
  - pose proof (sl_fuel _ _ Locals). pose proof (fc_fuel _ _ _ _ _ Before). lia.
Qed.

Theorem sibling_cases b G p f fd args h dest ret u s final :
  Setup b G -> SiblingBinding b f fd dest (List.length args) -> CallerAt b G p h u ->
  SiblingEntry b G h dest ret (machine u) s ->
  SiblingExit b G f fd args h s ret final ->
  (exists vs m, SiblingSuccess b G f args h u s ret final vs m) \/ SiblingStopped b G f args h s final.
Proof.
  intros SetupOk Binding Before Entry [Inline [Image _]].
  pose proof (checker_inlined_run_ref frontDepth f args h) as Ref.
  change (RunRef (siblingOriginal f args h) (siblingInline f args h)) in Ref.
  change (InternalExit G (checkerContext G f fd) (machine s) ret
    (W (b + 1763547)) (W (b + 1763554)) (exhaustedPC b) (siblingInline f args h) final) in Inline.
  destruct Inline as [[PC [Post [vs [m [Value [Mem Out]]]]]]|[Post Branch]].
  - left. exists vs,m. rewrite Value in Ref.
    split; [exact Post|]. split; [exact Value|]. split; [exact Ref|].
    split; [exact (reserved_rax G f fd vs (machine final) (sb_results _ _ _ _ _ Binding) Out)|].
    exact (sibling_at _ _ _ _ _ _ _ _ _ _ SetupOk Before Entry Post PC Mem Image).
  - right. split; [exact Post|].
    destruct Branch as [[PC [e [Value Plain]]]|[[PC Value]|PC]].
    + left. split; [exact PC|]. exists e. split; [exact Value|]. split; [|exact Plain].
      rewrite Value in Ref.
      destruct e; [exact (False_rect _ (proj1 Plain eq_refl))|exact Ref|exact Ref|exact Ref].
    + right. left. split; [exact PC|]. rewrite Value in Ref. exact (conj Value Ref).
    + right. right. exact PC.
Qed.
End X64CheckASiblingRun.
