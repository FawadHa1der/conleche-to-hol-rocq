(** One continuous trace from the job-count load to the address read
    by the selected GOT jump. The resolver values remain explicit. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64CallHoare
  X64ELFMainCall X64ELFMapping X64OutputFrame X64OutputSteps X64OutputBytes
  X64OutputBoundary X64OutputReturn X64PrintGuard X64CallerExecution X64CallerBytes
  X64Resident X64PLTImage X64PLTExecution X64PLTDispatch
  AguaLPhysicalLayout AguaLBufferCall AguaLELFMainCall AguaLELFCallerStack
  AguaLELFCallerReady AguaLELFChecker AguaLELFWholeImage AguaLELFCallerOutput
  AguaLCheckerImage AguaLNumericChecker AguaLELFVerdict AguaLProcessStatus AguaLPendingDriver.
Import X64Words X64 X64ExecutionBound X64CallHoare
  X64ELFMainCall X64ELFMapping X64OutputFrame X64OutputSteps X64OutputBytes
  X64OutputBoundary X64OutputReturn X64PrintGuard X64CallerExecution X64CallerBytes
  X64Resident X64PLTImage X64PLTExecution X64PLTDispatch
  AguaLPhysicalLayout AguaLBufferCall AguaLELFMainCall AguaLELFCallerStack
  AguaLELFCallerReady AguaLELFChecker AguaLELFWholeImage AguaLELFCallerOutput
  AguaLCheckerImage AguaLNumericChecker AguaLELFVerdict AguaLProcessStatus AguaLPendingDriver.
Open Scope Z_scope.
Unset Implicit Arguments.
From ConLeche Require Import X64MainReturnFrame.
Import X64MainReturnFrame.
Module AguaLELFPLT.

(** The CALL is the only write between the installed image and
    checker entry. Its stack slot is above the image. *)
Lemma entry_resident f b value base size ip sp input mode rs d :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+8)<wordModulus ->
  let old := putBuffer ip input (blank base size sp (dmem (withFrame base size sp mode rs d))) in
  let before := mainEntry f b value base size ip sp input mode rs d in
  Resident b (install f b value old) (dmem (callState before (returnPC b))).
Proof.
  intros Low Above Top old before.
  unfold before. rewrite (same_stack f b value base size ip sp input mode rs d).
  unfold callerPrior, callState. rewrite call_slot.
  exact (resident_store b (install f b value old) sp (U (returnPC b)) Low Above Top).
Qed.

Theorem caller_plt_loaded f text b value base size ip sp input mode rs d m :
  CheckerFile f text -> PLTFile f -> 0 <= b ->
  2642696+b <= Z.of_nat sp -> Z.of_nat (sp+8)<wordModulus ->
  let before := mainEntry f b value base size ip sp input mode rs d in
  Resident b (dmem (callState before (returnPC b))) m ->
  PLTLoaded b value m.
Proof.
  intros FileOK FilePLT Low Above Top before Kept.
  pose proof (entry_resident f b value base size ip sp input mode rs d Low Above Top) as First.
  exact (load_plt f text b value _ m FileOK Low ltac:(lia)
    (resident_trans _ _ _ _ First Kept) FilePLT).
Qed.

Local Opaque heapBase heapSize stackPointer checkerText filePins callerExecute
  pltExecute caller mainEntry.

Definition DispatchExecution image value input mode rs d :=
  let start := caller image 4194304 value heapBase heapSize inputBase stackPointer input mode rs d in
  let first := State start (site 4194304 1498871) in
  let before := mainEntry image 4194304 value heapBase heapSize inputBase stackPointer input mode rs d in
  let initial := callState before (returnPC 4194304) in
  let pins := filePins image in
  exists bound, forall bits, exists steps final rest branch n out last,
    (steps <= bound)%nat /\ (n <= 25)%nat /\
    drive pltExecute 10 first bits = Some (State initial (startPC 4194304),bits) /\
    drive pltExecute (9+Datatypes.S steps) first bits = Some (final,rest) /\
    drive pltExecute (9+(Datatypes.S steps+10+5)) first bits =
      Some (branch,skip (skip rest)) /\
    drive pltExecute (9+(Datatypes.S steps+10+5+n)) first bits = Some (out,last) /\
    drive pltExecute (9+(Datatypes.S steps+10+5+n)+1) first bits =
      Some (dispatched value (machine branch) out,last) /\
    (pc branch = W (1499863+4194304) <->
      regs (machine final) RDX <> W 1 /\ CompletedPending input pins) /\
    CheckerReturn 4194304 heapBase heapSize inputBase (pinPointer 4194304) stackPointer
      input pins initial (returnPC 4194304) final /\
    Evidence heapBase inputBase (pinPointer 4194304) input pins (machine final) /\
    Exact input pins (machine final) /\
    regs (machine branch) RDI = regs (machine final) RAX /\
    regs (machine branch) RSI = regs (machine final) RDX /\
    expectedStatus (machine branch) = exitCode (machine final) /\
    ImageAt image 4194304 (dmem (machine branch)) /\
    ImageAt image 4194304 (dmem (machine out)) /\
    Output 4194304 (machine branch) out /\
    PLTLoaded 4194304 value (dmem (machine out)) /\
    pc out = site 4194304 (stub (machine branch)) /\
    load 8 (dmem (machine out)) (site 4194304 (slot (machine branch))) =
      Some (U (pc (dispatched value (machine branch) out))) /\
    regs (machine out) RSP = callSP (machine branch) /\
    load 8 (dmem (machine out)) (callSP (machine branch)) =
      Some (U (returnPoint 4194304 (machine branch))) /\
    CallFrame stackPointer (dmem initial) (machine branch) out /\
    (forall resumed target choices,
      LibraryReturn 4194304 (dispatched value (machine branch) out) resumed target ->
      exists m e tail, (m <= 4)%nat /\
        drive pltExecute m resumed choices = Some (State e target,tail) /\
        regs e RAX = W (exitCode (machine final)) /\
        regs e RSP = add (add (regs (machine branch) RSP) (W 8)) (W 8) /\
        dmem e = dmem (machine resumed)).

Theorem caller_dispatch image value input mode rs d :
  GuardFile image checkerText ->
  FileAt image 1494775 selectText -> FileAt image 1494933 serialText ->
  FileAt image 1495731 outputText -> PLTFile image ->
  Z.of_nat (List.length input) <= 64110976827376 -> jobs mode < 2 ->
  DispatchExecution image value input mode rs d.
Proof.
  intros FileOK Select Serial Slice FilePLT Space Few.
  pose proof (caller_output image value input mode rs d FileOK Select Serial Slice Space Few)
    as Trace.
  unfold CallerExecution in Trace. cbv beta zeta in Trace.
  destruct Trace as [_ [bound Run]].
  cbv beta delta [DispatchExecution]. intros start first before initial pins.
  exists bound. intro bits.
  destruct (Run bits) as
    (steps & final & rest & branch & n & out & last & Limit & Cost & _ & Entry & Check &
     Reach & Send & Accept & Return & EvidenceOK & Status & Arg1 & Arg2 & Exit & Image &
     AtCall & Result & Stack & Ret & Kept & Words & Library).
  pose proof (caller_plt_loaded image checkerText 4194304 value heapBase heapSize
    inputBase stackPointer input mode rs d (dmem (machine out))
    (checker_slices_at _ _ FileOK) FilePLT ltac:(lia) ltac:(rewrite stack_address; lia)
    ltac:(rewrite Nat2Z.inj_add, stack_address; unfold wordModulus; lia) Kept) as Loaded.
  exists steps,final,rest,branch,n,out,last.
  split; [exact Limit|]. split; [exact Cost|].
  split; [exact (lift_caller _ _ _ _ Entry)|].
  split; [exact (lift_caller _ _ _ _ Check)|].
  split; [exact (lift_caller _ _ _ _ Reach)|].
  split; [exact (lift_caller _ _ _ _ Send)|].
  split; [exact (to_resolver_value _ _ _ _ _ _ _ _ Send Result Loaded)|].
  split; [exact Accept|]. split; [exact Return|]. split; [exact EvidenceOK|].
  split; [exact Status|]. split; [exact Arg1|]. split; [exact Arg2|]. split; [exact Exit|].
  split; [exact Image|]. split; [exact AtCall|]. split; [exact Result|].
  split; [exact Loaded|]. split; [exact (stub_pc _ _ _ Result)|].
  split; [exact (slot_pointer 4194304 value (machine branch) out Loaded)|].
  split; [exact Stack|]. split; [exact Ret|].
  split; [exact Words|].
  intros resumed target choices Resume.
  destruct (Library resumed target choices Resume) as (m & e & tail & Bound & RunTail & Facts).
  exists m,e,tail. split; [exact Bound|]. split; [exact (lift_caller _ _ _ _ RunTail)|exact Facts].
Qed.

End AguaLELFPLT.
Print Assumptions AguaLELFPLT.caller_dispatch.
