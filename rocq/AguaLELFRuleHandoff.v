(** Lift every concrete x64 ELF acceptance theorem in AguaLELFVerdict
    to carry the unconditional Phase-A environment-bank, published-recursor,
    and active-stack invariants proved in AguaLPendingRuleHandoff. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64ELFMapping X64ELFCall X64ELFContent
  X64ExecutionBound X64NumericExecution AguaLPhysicalMemory AguaLCheckerImage
  AguaL AguaLNumericChecker AguaLCheckerABIResult AguaLDriverPhases AguaLDriverPhaseHeap
  AguaLBufferCall AguaLELFChecker AguaCheckerDriverAcceptance
  AguaLPendingPhaseB AguaLPendingDriver AguaLELFPending AguaLPendingChecks
  AguaLDriverErrorObservation AguaLAbortClass AguaLDriverAbortClass AguaLPendingFailure
  AguaLProcessStatus AguaLPendingFailedReads X64CallHoare X64ELFMainCall
  AguaLELFMainCall AguaLELFMainImage X64MainMoves AguaLELFCallerImage AguaLProtectedChecker
  X64MainTail AguaLELFTailImage AguaLProtectedPair AguaLPhysicalLayout
  AguaLTrampolineExit X64SetupStoreBytes X64Memory X64PrintGuard AguaLELFGuardImage
  AguaLELFVerdict AguaLPendingRuleBanks AguaLPendingRuleRecursor
  AguaLPendingRuleIndexListStack AguaLPendingRuleHandoff.
Import X64Words X64 X64ELFMapping X64ELFCall X64ELFContent
  X64ExecutionBound X64NumericExecution AguaLPhysicalMemory AguaLCheckerImage
  AguaLNumericChecker AguaLCheckerABIResult AguaLBufferCall AguaLELFChecker
  AguaLDriverPhaseHeap AguaLPendingPhaseB AguaLPendingDriver AguaLELFPending
  AguaLPendingChecks AguaLDriverErrorObservation AguaLAbortClass AguaLDriverAbortClass
  AguaLPendingFailure X64CallHoare X64ELFMainCall AguaLELFMainCall AguaLELFMainImage
  X64MainMoves AguaLELFCallerImage AguaLProtectedChecker X64MainTail AguaLELFTailImage
  AguaLProtectedPair AguaLPhysicalLayout AguaLTrampolineExit X64SetupStoreBytes
  X64PrintGuard AguaLELFGuardImage AguaLELFVerdict.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFRuleHandoff.

Definition RuleEvidence base ip pp input pins d :=
  (regs d RDX = W 0 -> regs d RAX = checkerAccept ->
   exists m count last,
     Handoff input pins m count /\
     AguaLPendingRuleBanks.Live m /\
     AguaLPendingRuleRecursor.Published input pins m /\
     AguaLPendingRuleIndexListStack.Stack input pins m /\
     PendingRun m count last /\
     Checks m count last /\
     MemRel (returnLayout base ip pp input pins) last (dmem d)) /\
  (regs d RDX = W 2 ->
    Listed (regs d RAX) /\
    (checker_error_tag (regs d RAX) <> W 0 -> Tagged input pins (regs d RAX))).

Lemma enrich base ip pp input pins d :
  Evidence base ip pp input pins d ->
  RuleEvidence base ip pp input pins d.
Proof.
  intros [Accept Reject]. split; [|exact Reject].
  intros Status Code.
  destruct (Accept Status Code) as (m & count & last & Hand & Run & Checked & Rel).
  destruct (AguaLPendingRuleHandoff.handoff_invariant input pins m count Hand)
    as (Live & Published & Stack).
  exists m, count, last.
  exact (conj Hand (conj Live (conj Published (conj Stack (conj Run (conj Checked Rel)))))).
Qed.

Theorem bytes_verdict_rules other value input pins target d :
  Z.of_nat (List.length input) + Z.of_nat (List.length pins) <= 64110976827376 ->
  let initial := mapped (checkerFileBytes other checkerText) 4194304 value
    (prepared input pins target d) in
  exists bound, forall bits, exists steps final rest,
    (steps <= bound)%nat /\
    drive numericExecute steps (State initial (W (1675062 + 4194304))) bits = Some (final,rest) /\
    CheckerReturn 4194304 heapBase heapSize inputBase (pinBase input) stackPointer
      input pins initial target final /\
    DriverOutcome initial target input pins final /\
    AguaLDriverPhases.PhaseObservation input pins (machine final) /\
    Reply heapBase inputBase (pinBase input) input pins (machine final) /\
    Verdict heapBase inputBase (pinBase input) input pins (machine final) /\
    RuleEvidence heapBase inputBase (pinBase input) input pins (machine final).
Proof.
  intro Space. destruct (bytes_verdict other value input pins target d Space) as [bound Run].
  exists bound. intro bits.
  destruct (Run bits) as
    (steps & final & rest & Limit & Exec & Return & Outcome & Phase & Heap & Result & Ev).
  exists steps, final, rest.
  exact (conj Limit (conj Exec (conj Return (conj Outcome (conj Phase (conj Heap (conj Result
    (enrich _ _ _ _ _ _ Ev)))))))).
Qed.

Theorem bytes_status_rules other value input pins target d :
  Z.of_nat (List.length input) + Z.of_nat (List.length pins) <= 64110976827376 ->
  let initial := mapped (checkerFileBytes other checkerText) 4194304 value
    (prepared input pins target d) in
  exists bound, forall bits, exists steps final rest,
    (steps <= bound)%nat /\
    drive numericExecute steps (State initial (W (1675062 + 4194304))) bits = Some (final,rest) /\
    CheckerReturn 4194304 heapBase heapSize inputBase (pinBase input) stackPointer
      input pins initial target final /\
    DriverOutcome initial target input pins final /\
    AguaLDriverPhases.PhaseObservation input pins (machine final) /\
    Reply heapBase inputBase (pinBase input) input pins (machine final) /\
    Verdict heapBase inputBase (pinBase input) input pins (machine final) /\
    RuleEvidence heapBase inputBase (pinBase input) input pins (machine final) /\
    AguaLProcessStatus.Exact input pins (machine final) /\
    (forall t, t = 1 \/ t = 2 ->
      AguaLProcessStatus.exitCode (machine final) = t ->
      regs (machine final) RDX = W 2 /\
      checker_error_tag (regs (machine final) RAX) = W t /\
      (AguaLDriverPhases.phaseA input pins = AguaL.Error (AguaL.Aborted (regs (machine final) RAX)) \/
       AguaLPendingFailedReads.FailureTrace input pins (regs (machine final) RAX))).
Proof.
  intro Space. destruct (bytes_status other value input pins target d Space) as [bound Run].
  exists bound. intro bits.
  destruct (Run bits) as
    (steps & final & rest & Limit & Exec & Return & Outcome & Phase & Heap & Result & Ev & Exit & Origin).
  exists steps, final, rest.
  exact (conj Limit (conj Exec (conj Return (conj Outcome (conj Phase (conj Heap (conj Result
    (conj (enrich _ _ _ _ _ _ Ev) (conj Exit Origin))))))))).
Qed.

Theorem main_call_status_rules other value input pins d :
  Z.of_nat (List.length input) <= 64110976827376 ->
  Z.of_nat (List.length pins) = 1441908 ->
  let image := callerBytes other checkerText pins in
  let before := prior image 4194304 value heapBase heapSize inputBase stackPointer input d in
  let initial := callState before (returnPC 4194304) in
  exists bound, forall bits, exists steps final rest after,
    (steps <= bound)%nat /\
    drive numericExecute (Datatypes.S steps) (State before (callPC 4194304)) bits =
      Some (final,rest) /\
    drive numericExecute (Datatypes.S steps + 2) (State before (callPC 4194304)) bits =
      Some (after,rest) /\
    pc after = W (1499055 + 4194304) /\
    regs (machine after) RDI = regs (machine final) RAX /\
    regs (machine after) RSI = regs (machine final) RDX /\
    dmem (machine after) = dmem (machine final) /\
    CheckerReturn 4194304 heapBase heapSize inputBase (pinPointer 4194304) stackPointer
      input pins initial (returnPC 4194304) final /\
    DriverOutcome initial (returnPC 4194304) input pins final /\
    RuleEvidence heapBase inputBase (pinPointer 4194304) input pins (machine final) /\
    AguaLProcessStatus.Exact input pins (machine final) /\
    (forall t, t = 1 \/ t = 2 ->
      AguaLProcessStatus.exitCode (machine final) = t ->
      regs (machine final) RDX = W 2 /\
      checker_error_tag (regs (machine final) RAX) = W t /\
      (AguaLDriverPhases.phaseA input pins = AguaL.Error (AguaL.Aborted (regs (machine final) RAX)) \/
       AguaLPendingFailedReads.FailureTrace input pins (regs (machine final) RAX))).
Proof.
  intros Space Length.
  destruct (main_call_status other value input pins d Space Length) as [bound Run].
  exists bound. intro bits.
  destruct (Run bits) as
    (steps & final & rest & after & Limit & First & Next & PC & RDIW & RSIW & Frame &
     Return & Outcome & Ev & Exit & Origin).
  exists steps, final, rest, after.
  exact (conj Limit (conj First (conj Next (conj PC (conj RDIW (conj RSIW (conj Frame
    (conj Return (conj Outcome (conj (enrich _ _ _ _ _ _ Ev) (conj Exit Origin))))))))))).
Qed.

Theorem main_tail_status_rules other value input pins save d :
  Z.of_nat (List.length input) <= 64110976827376 ->
  Z.of_nat (List.length pins) = 1441908 ->
  (List.length save = 48)%nat ->
  let image := tailBytes other checkerText pins in
  let before := prior image 4194304 value heapBase heapSize inputBase stackPointer input (framed stackPointer save d) in
  let initial := callState before (returnPC 4194304) in
  exists bound, forall bits, exists steps final rest after,
    (steps <= bound)%nat /\
    drive numericExecute (Datatypes.S steps) (State before (callPC 4194304)) bits =
      Some (final,rest) /\
    drive numericExecute (Datatypes.S steps + 10) (State before (callPC 4194304)) bits =
      Some (after,rest) /\
    pc after = printPC 4194304 /\
    regs (machine after) RSP = address (stackPointer+384) /\
    regs (machine after) RDI = regs (machine final) RAX /\
    regs (machine after) RSI = regs (machine final) RDX /\
    dmem (machine after) = dmem (machine final) /\
    CheckerReturn 4194304 heapBase heapSize inputBase (pinPointer 4194304) stackPointer
      input pins initial (returnPC 4194304) final /\
    DriverOutcome initial (returnPC 4194304) input pins final /\
    RuleEvidence heapBase inputBase (pinPointer 4194304) input pins (machine final) /\
    AguaLProcessStatus.Exact input pins (machine final) /\
    (forall t, t = 1 \/ t = 2 ->
      AguaLProcessStatus.exitCode (machine final) = t ->
      regs (machine final) RDX = W 2 /\
      checker_error_tag (regs (machine final) RAX) = W t /\
      (AguaLDriverPhases.phaseA input pins = AguaL.Error (AguaL.Aborted (regs (machine final) RAX)) \/
       AguaLPendingFailedReads.FailureTrace input pins (regs (machine final) RAX))).
Proof.
  intros Space Length Saved.
  destruct (main_tail_status other value input pins save d Space Length Saved) as [bound Run].
  exists bound. intro bits.
  destruct (Run bits) as
    (steps & final & rest & after & Limit & First & Next & PC & SP & RDIW & RSIW & Frame &
     Return & Outcome & Ev & Exit & Origin).
  exists steps, final, rest, after.
  exact (conj Limit (conj First (conj Next (conj PC (conj SP (conj RDIW (conj RSIW (conj Frame
    (conj Return (conj Outcome (conj (enrich _ _ _ _ _ _ Ev) (conj Exit Origin)))))))))))).
Qed.

Theorem main_guard_status_rules other value input pins save gap d :
  Z.of_nat (List.length input) <= 64110976827376 ->
  Z.of_nat (List.length pins) = 1441908 ->
  (List.length save = 48)%nat ->
  Z.of_nat (List.length gap) = 731 ->
  let image := guardBytes other checkerText pins gap in
  let before := prior image 4194304 value heapBase heapSize inputBase stackPointer input (framed stackPointer save d) in
  let initial := callState before (returnPC 4194304) in
  exists bound, forall bits, exists steps final rest after branch,
    (steps <= bound)%nat /\
    drive numericExecute (Datatypes.S steps) (State before (callPC 4194304)) bits =
      Some (final,rest) /\
    drive numericExecute (Datatypes.S steps + 10) (State before (callPC 4194304)) bits =
      Some (after,rest) /\
    drive numericExecute (Datatypes.S steps + 10 + 5) (State before (callPC 4194304)) bits =
      Some (branch,skip (skip rest)) /\
    (pc branch = W (1499863 + 4194304) <->
       regs (machine final) RDX <> W 1 /\ CompletedPending input pins) /\
    (pc branch <> W (1499863 + 4194304) -> pc branch = W (1499827 + 4194304)) /\
    regs (machine branch) RSP = address (stackPointer+376) /\
    pc after = printPC 4194304 /\
    regs (machine after) RSP = address (stackPointer+384) /\
    regs (machine after) RDI = regs (machine final) RAX /\
    regs (machine after) RSI = regs (machine final) RDX /\
    dmem (machine after) = dmem (machine final) /\
    CheckerReturn 4194304 heapBase heapSize inputBase (pinPointer 4194304) stackPointer
      input pins initial (returnPC 4194304) final /\
    DriverOutcome initial (returnPC 4194304) input pins final /\
    RuleEvidence heapBase inputBase (pinPointer 4194304) input pins (machine final) /\
    AguaLProcessStatus.Exact input pins (machine final) /\
    (forall t, t = 1 \/ t = 2 ->
      AguaLProcessStatus.exitCode (machine final) = t ->
      regs (machine final) RDX = W 2 /\
      checker_error_tag (regs (machine final) RAX) = W t /\
      (AguaLDriverPhases.phaseA input pins = AguaL.Error (AguaL.Aborted (regs (machine final) RAX)) \/
       AguaLPendingFailedReads.FailureTrace input pins (regs (machine final) RAX))).
Proof.
  intros Space Length Saved Width.
  destruct (main_guard_status other value input pins save gap d Space Length Saved Width) as [bound Run].
  exists bound. intro bits.
  destruct (Run bits) as
    (steps & final & rest & after & branch & Limit & First & Through & Gate & Acc & Rej &
     BranchSP & PC & SP & RDIW & RSIW & Frame & Return & Outcome & Ev & Exit & Origin).
  exists steps, final, rest, after, branch.
  exact (conj Limit (conj First (conj Through (conj Gate (conj Acc (conj Rej (conj BranchSP
    (conj PC (conj SP (conj RDIW (conj RSIW (conj Frame (conj Return (conj Outcome
      (conj (enrich _ _ _ _ _ _ Ev) (conj Exit Origin)))))))))))))))).
Qed.

End AguaLELFRuleHandoff.
Print Assumptions
  AguaLELFRuleHandoff.enrich
  AguaLELFRuleHandoff.bytes_verdict_rules
  AguaLELFRuleHandoff.bytes_status_rules
  AguaLELFRuleHandoff.main_call_status_rules
  AguaLELFRuleHandoff.main_tail_status_rules
  AguaLELFRuleHandoff.main_guard_status_rules.
