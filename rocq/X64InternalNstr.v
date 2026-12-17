(** Apply the checked internal compiler and indexed executable to the
    actual first intern_nstr call. Its register arguments, R14, return
    address and stack space are consequences of StringEntryResult. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64CodeOverlay X64ExecutionBound
  X64NumericExecution X64AbiMemRelHidden X64InternalExit X64InternalImage
  X64CheckerInternal X64RomCommitSource X64RomStringCallBytes X64RomStringCallRun
  AguaL AguaLCompileContext AguaLFunctionAllocation AguaLWFCalleeEntry
  AguaLNoCallFunctionComplete AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalReturn
  AguaLStatementPost AguaLStatementContract AguaLAbiLayout AguaLAbiBinaryCode
  AguaCheckerTable AguaCheckerSourceProgram AguaCheckerInlinedProgram AguaCheckerInlinedPart025.
Import ListNotations X64Words X64 X64CodeOverlay X64ExecutionBound X64NumericExecution
  X64AbiMemRelHidden X64InternalExit X64InternalImage X64CheckerInternal
  X64RomCommitSource X64RomStringCallBytes X64RomStringCallRun
  AguaLCompileContext AguaLFunctionAllocation AguaLWFCalleeEntry
  AguaLNoCallFunctionComplete AguaLPhysicalLayout AguaLPhysicalMemory AguaLPhysicalReturn
  AguaLStatementPost AguaLStatementContract AguaLAbiLayout AguaLAbiBinaryCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64InternalNstr.

Definition nstrArgs := [W 0; W 0; W 2].

Lemma nstr_lookup :
  AguaL.lookup AguaCheckerInlinedProgram "intern_nstr" = Some AguaCheckerInlinedFn0826.
Proof. reflexivity. Qed.

Lemma nstr_frame : functionFrame AguaCheckerInlinedFn0826 = 16%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma nstr_incoming d :
  regs d RDI = W 0 -> regs d R8 = W 0 -> regs d R9 = W 2 ->
  IncomingABI AguaCheckerInlinedFn0826 nstrArgs d.
Proof.
  intros Parent Pointer Size. constructor.
  - change (forall j r, nth_error [RDI; R8; R9] j = Some r ->
      regs d r = nth j nstrArgs (W 0)).
    intros [|[|[|[|j]]]] r Hit; cbn [nth_error] in Hit; try discriminate;
      injection Hit as Eq; subst r.
    + exact Parent.
    + exact Pointer.
    + exact Size.
  - intro Longer. change (6 < 3)%nat in Longer. lia.
Qed.

Local Opaque abiFuelM abiFuel AguaCheckerSourceProgram AguaCheckerInlinedProgram
  checkerTable advancedHeap.

Lemma nstr_space G d :
  U (regs d RSP) - Z.of_nat (stackLow G) = 1073741536 ->
  UncheckedSpace G (checkerContext G "intern_nstr" AguaCheckerInlinedFn0826)
    checkerStacks "intern_nstr" AguaCheckerInlinedFn0826 d.
Proof.
  intros Space _ _. rewrite nstr_frame, Space. change (128 <= 1073741536). lia.
Qed.

Lemma nstr_counter d :
  U (regs d R14) = 4611686018427366515 -> U (regs d R14) < Z.of_nat abiFuelM.
Proof.
  intro Fuel. rewrite Fuel, abi_fuel_binary.
  change (4611686018427366515 < 4611686018427387902). lia.
Qed.

Definition NstrExit b G input pins v :=
  CheckerExit b G "intern_nstr" AguaCheckerInlinedFn0826 (machine v) (returnPC b)
    abiFuelM nstrArgs (advancedHeap input pins).

Theorem run_nstr b G input pins origin v :
  0 <= b -> 2633170 + b < wordModulus ->
  LayoutOk G -> layoutTable G = checkerTable ->
  LoadedImage (checkerImage b) (dmem (machine v)) -> LayoutApart (checkerImage b) G ->
  StringEntryResult b G input pins origin v ->
  exists bound, forall bits, exists steps final rest,
    (steps <= bound)%nat /\
    drive numericExecute steps v bits = Some (final,rest) /\
    NstrExit b G input pins v final.
Proof.
  intros Low High Layout Table Loaded Apart Result.
  destruct Result as [PC _ Memory Bounds Space Base Fuel Parent Pointer Size Return].
  pose proof (checker_internal_call b G "intern_nstr" AguaCheckerInlinedFn0826
    (machine v) (returnPC b) abiFuelM nstrArgs (advancedHeap input pins)
    Low High Layout Table nstr_lookup Loaded Apart Memory Base Bounds eq_refl
    ltac:(change (3 <= 6)%nat; lia)
    (nstr_incoming (machine v) Parent Pointer Size)
    (nstr_space G (machine v) Space) (nstr_counter (machine v) Fuel) Return) as Run.
  assert (Entry : checkerLabel b (functionLabel "intern_nstr") = pc v).
  { rewrite PC. exact (nstr_pc b). }
  rewrite Entry in Run. destruct v as [d p]. exact Run.
Qed.

(** One inlining round accounts for the source fuel difference. A normal
    exit returns to the saved address with the source result in RAX. *)
Definition nstrRun input pins :=
  AguaL.run AguaCheckerSourceProgram abiFuel "intern_nstr" nstrArgs (advancedHeap input pins).

Lemma nstr_source_fuel : Datatypes.S abiFuelM = abiFuel.
Proof.
  rewrite <- abi_fuel_allowance. unfold abiInl. rewrite Nat.add_1_r. reflexivity.
Qed.

Lemma nstr_rax G vs d :
  ResultOut (checkerContext G "intern_nstr" AguaCheckerInlinedFn0826) vs d ->
  regs d RAX = hd (W 0) vs.
Proof.
  intros [_ Out].
  assert (One : (0 < resultCount (checkerContext G "intern_nstr" AguaCheckerInlinedFn0826))%nat).
  { change (0 < 1)%nat. lia. }
  specialize (Out O One). destruct vs; exact Out.
Qed.

Theorem nstr_exit_cases b G input pins v final :
  NstrExit b G input pins v final ->
  let d := machine v in let u := machine final in
  (pc final = returnPC b /\ TPost G 0 d u /\
    exists vs m, nstrRun input pins = AguaL.Ok (vs,m) /\
      MemRel G m (dmem u) /\ regs u RAX = hd (W 0) vs) \/
  (GPost G (frameTop d 0) d u /\
    ((pc final = W (b + 1763547) /\
       exists e, nstrRun input pins = AguaL.Error e /\ PlainError e) \/
     (pc final = W (b + 1763554) /\
       nstrRun input pins = AguaL.Error (AguaL.Aborted (regs u RBX))) \/
     pc final = W (b + 1763538))).
Proof.
  intros [_ Exit] d u. rewrite nstr_source_fuel in Exit.
  destruct Exit as [[PC [Post [vs [m [Run [Memory Out]]]]]]|Other].
  - left. split; [exact PC|]. split; [exact Post|].
    exists vs,m. exact (conj Run (conj Memory (nstr_rax G vs u Out))).
  - right. exact Other.
Qed.
End X64InternalNstr.
Print Assumptions X64InternalNstr.nstr_lookup.
Print Assumptions X64InternalNstr.run_nstr.
Print Assumptions X64InternalNstr.nstr_exit_cases.
