(** These calls are siblings of intern_reserved_pins in check_a, one
    source depth above the calls inside that function. The physical
    counter continues from the previous return without a reset. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CodeOverlay X64ExecutionBound
  X64NumericExecution X64InternalExit X64InternalImage X64CheckerInternal X64CheckerLoopCall
  X64CheckerCallBytes X64RomPairFrame X64RomPairRun X64ReservedRun X64ReservedTrace
  X64FrontCallBytes X64FrontCallFrame AguaL AguaLCompileContext AguaLFunctionAllocation
  AguaLWFCalleeEntry AguaLNoCallFunctionComplete AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalReturn AguaLStatementPost AguaLStatementContract AguaLInlineRun AguaLAbiLayout
  AguaCheckerTable AguaCheckerSourceProgram AguaCheckerInlinedProgram AguaCheckerInlineProgram
  AguaCheckerInlinedPart004 AguaCheckerInlinedPart016 AguaCheckerInlinedPart025.
Import ListNotations X64Words X64 X64Memory X64CodeOverlay X64ExecutionBound
  X64NumericExecution X64InternalExit X64InternalImage X64CheckerInternal X64CheckerLoopCall
  X64CheckerCallBytes X64RomPairFrame X64RomPairRun X64ReservedRun X64ReservedTrace
  X64FrontCallBytes X64FrontCallFrame AguaLCompileContext AguaLFunctionAllocation
  AguaLWFCalleeEntry AguaLNoCallFunctionComplete AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLPhysicalReturn AguaLStatementPost AguaLStatementContract AguaLInlineRun AguaLAbiLayout.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64FrontRun.

Record NullaryBinding b f fd dest : Prop := {
  nb_lookup : AguaL.lookup AguaCheckerInlinedProgram f = Some fd;
  nb_label : checkerLabel b (functionLabel f) = dest;
  nb_count : AguaL.nparams fd = 0%nat;
  nb_frame : (functionFrame fd <= 4)%nat;
  nb_results : statementResults (AguaL.body fd) = 1%nat
}.

Lemma builtin_binding b :
  NullaryBinding b "builtin_prelude" AguaCheckerInlinedFn0128 (builtinPC b).
Proof.
  constructor.
  - reflexivity.
  - refine (indexed_pc "ca_f_builtin_prelude" 315923 b _ _).
    + vm_compute. reflexivity.
    + intro Eq. apply (f_equal U) in Eq. rewrite !U_W in Eq. discriminate.
  - reflexivity.
  - vm_compute. lia.
  - reflexivity.
Qed.
Lemma front_binding b :
  NullaryBinding b "front_run" AguaCheckerInlinedFn0533 (frontPC b).
Proof.
  constructor.
  - reflexivity.
  - refine (indexed_pc "ca_f_front_run" 496534 b _ _).
    + vm_compute. reflexivity.
    + intro Eq. apply (f_equal U) in Eq. rewrite !U_W in Eq. discriminate.
  - reflexivity.
  - vm_compute. lia.
  - reflexivity.
Qed.
Lemma all_pins_binding b :
  NullaryBinding b "intern_all_pins" AguaCheckerInlinedFn0810 (allPinsPC b).
Proof.
  constructor.
  - reflexivity.
  - refine (indexed_pc "ca_f_intern_all_pins" 615909 b _ _).
    + vm_compute. reflexivity.
    + intro Eq. apply (f_equal U) in Eq. rewrite !U_W in Eq. discriminate.
  - reflexivity.
  - vm_compute. lia.
  - reflexivity.
Qed.

Local Opaque checkerTable AguaCheckerInlinedProgram AguaCheckerSourceProgram
  abiFuelM secondDepth drive numericExecute.
Definition frontDepth := Datatypes.S secondDepth.
Definition frontInline f h := AguaL.run AguaCheckerInlinedProgram frontDepth f [] h.
Definition frontOriginal f h :=
  AguaL.run AguaCheckerSourceProgram (Datatypes.S frontDepth) f [] h.
Definition FrontExit b G f fd h s ret final :=
  InlinedExit b G f fd (machine s) ret frontDepth [] h final /\
  CheckerExit b G f fd (machine s) ret frontDepth [] h final.

Lemma front_space G f fd u :
  (functionFrame fd <= 4)%nat -> Distance G u = 1073741752 ->
  UncheckedSpace G (checkerContext G f fd) checkerStacks f fd u.
Proof. intros Frame Space _ _. unfold Distance in Space. rewrite Space. lia. Qed.

Theorem run_nullary b G p f fd h dest ret u s :
  Setup b G -> NullaryBinding b f fd dest -> CallerAt b G p h u ->
  NullaryEntry b G h dest ret (machine u) s ->
  exists bound, forall bits, exists steps final rest,
    (steps <= bound)%nat /\
    drive numericExecute steps s bits = Some (final,rest) /\
    FrontExit b G f fd h s ret final.
Proof.
  intros [Layout Size Table Apart Low High] [Lookup Label Arity Frame _] Before
    [_ PC Loaded Memory Bounds Space Base Return _ Burn _ _ _ _].
  assert (Depth : U (regs (machine s) R14) < Z.of_nat frontDepth).
  { pose proof (reserved_depth _ _ (fc_fuel _ _ _ _ _ Before) Burn) as Fit.
    unfold frontDepth. rewrite Nat2Z.inj_succ. lia. }
  assert (Short : (AguaL.nparams fd <= List.length argRegs)%nat)
    by (rewrite Arity; lia).
  pose proof (checker_loop_call b G f fd (machine s) ret frontDepth [] h
    Low High Layout Table Lookup Loaded Apart Memory Base Bounds (eq_sym Arity) Short
    (reserved_incoming fd (machine u) (machine s) false Arity ltac:(discriminate))
    (front_space G f fd (machine s) Frame Space) Depth Return) as Run.
  rewrite Label, <- PC in Run. destruct s as [t pc0]. exact Run.
Qed.

Definition FrontStopped b G f h s final :=
  GPost G (frameTop (machine s) 0) (machine s) (machine final) /\
  ((pc final = W (b + 1763547) /\
     exists e, frontInline f h = AguaL.Error e /\
       frontOriginal f h = AguaL.Error e /\ PlainError e) \/
   (pc final = W (b + 1763554) /\
     frontInline f h = AguaL.Error (AguaL.Aborted (regs (machine final) RBX)) /\
     frontOriginal f h = AguaL.Error (AguaL.Aborted (regs (machine final) RBX))) \/
   pc final = exhaustedPC b).

Definition FrontSuccess b G f h u s ret final vs m :=
  TPost G 0 (machine s) (machine final) /\
  frontInline f h = AguaL.Ok (vs,m) /\ frontOriginal f h = AguaL.Ok (vs,m) /\
  regs (machine final) RAX = hd (W 0) vs /\
  CallerLocals (machine u) (machine final) /\ CallerAt b G ret m final.

Lemma returned_at b G p h dest ret u s final m :
  Setup b G -> CallerAt b G p h u -> NullaryEntry b G h dest ret (machine u) s ->
  TPost G 0 (machine s) (machine final) -> pc final = ret ->
  MemRel G m (dmem (machine final)) -> LoadedImage (checkerImage b) (dmem (machine final)) ->
  CallerLocals (machine u) (machine final) /\ CallerAt b G ret m final.
Proof.
  intros SetupOk Before Entry Post PC Memory Image.
  pose proof (restore_caller _ _ _ _ _ _ _ _ _ SetupOk Before Entry Post) as Locals.
  split; [exact Locals|]. constructor.
  - exact PC.
  - exact Memory.
  - exact Image.
  - unfold Distance. rewrite (cl_sp _ _ Locals). exact (fc_space _ _ _ _ _ Before).
  - rewrite (tp_table Post). exact (ne_table _ _ _ _ _ _ _ Entry).
  - pose proof (cl_fuel _ _ Locals). pose proof (fc_fuel _ _ _ _ _ Before). lia.
Qed.

Theorem front_cases b G p f fd h dest ret u s final :
  Setup b G -> NullaryBinding b f fd dest -> CallerAt b G p h u ->
  NullaryEntry b G h dest ret (machine u) s ->
  FrontExit b G f fd h s ret final ->
  (exists vs m, FrontSuccess b G f h u s ret final vs m) \/ FrontStopped b G f h s final.
Proof.
  intros SetupOk Binding Before Entry [Inline [Image _]].
  pose proof (checker_inlined_run_ref frontDepth f [] h) as Ref.
  change (RunRef (frontOriginal f h) (frontInline f h)) in Ref.
  change (InternalExit G (checkerContext G f fd) (machine s) ret
    (W (b + 1763547)) (W (b + 1763554)) (exhaustedPC b) (frontInline f h) final) in Inline.
  destruct Inline as [[PC [Post [vs [m [Value [Mem Out]]]]]]|[Post Branch]].
  - left. exists vs,m. rewrite Value in Ref.
    split; [exact Post|]. split; [exact Value|]. split; [exact Ref|].
    split; [exact (reserved_rax G f fd vs (machine final) (nb_results _ _ _ _ Binding) Out)|].
    exact (returned_at _ _ _ _ _ _ _ _ _ _ SetupOk Before Entry Post PC Mem Image).
  - right. split; [exact Post|].
    destruct Branch as [[PC [e [Value Plain]]]|[[PC Value]|PC]].
    + left. split; [exact PC|]. exists e. split; [exact Value|]. split; [|exact Plain].
      rewrite Value in Ref.
      destruct e; [exact (False_rect _ (proj1 Plain eq_refl))|exact Ref|exact Ref|exact Ref].
    + right. left. split; [exact PC|]. rewrite Value in Ref. exact (conj Value Ref).
    + right. right. exact PC.
Qed.
End X64FrontRun.
