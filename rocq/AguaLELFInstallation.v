(** Use a single execution to join the ELF outcome, the actual byte
    parser, the indexed declaration rows, the installation traversal
    and the subsequent queue of value-group checks. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Frontend X64Words X64 X64ExecutionBound X64NumericExecution
  X64ELFMapping X64ELFCall X64ELFContent AguaL AguaLAbiLayout AguaLPhysicalMemory
  AguaLBufferCall AguaLCheckerImage AguaLNumericChecker AguaLCheckerABIResult
  AguaLDriverSuccess AguaLDriverPhases AguaLDriverPhaseHeap AguaLELFChecker AguaLELFPending
  AguaCheckerSourceProgram AguaCheckerEntryAfterFrontend AguaCheckerDriverAcceptance
  AguaLFrontAllFileFast AguaLFrontFullDeclarationArena AguaLPreparedSourceRows
  AguaLDriverSourceRows AguaLELFSourceRows AguaLInstallationCount
  AguaLPendingMarker AguaLPendingPhaseB AguaLPendingDriver AguaLPendingChecks
  AguaLPendingDecode AguaLPendingLoaded AguaLPendingDecodedCalls.
Import ListNotations X64Words X64 X64ExecutionBound X64NumericExecution X64ELFMapping
  X64ELFCall X64ELFContent AguaLAbiLayout AguaLPhysicalMemory AguaLBufferCall
  AguaLCheckerImage AguaLNumericChecker AguaLCheckerABIResult AguaLDriverPhases
  AguaLDriverPhaseHeap AguaLELFChecker AguaLELFPending AguaLFrontAllFileFast
  AguaLFrontFullDeclarationArena AguaLPreparedSourceRows AguaLDriverSourceRows
  AguaLInstallationCount AguaLPendingMarker AguaLPendingPhaseB AguaLPendingDriver
  AguaLPendingChecks.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFInstallation.

Local Opaque phaseA phaseB phases marker U W abiFuelM preparedDecls
  AguaCheckerSourceProgram checkerAfterPreparation AguaL.exec.

Definition PreparedTraversal input m count :=
  exists user levels start raw k signal last,
    Parsed input user /\ SourceRows user levels (AguaL.heap start) raw /\
    abiFuelM = Datatypes.S k /\ [marker count] = AguaL.retVal signal /\ m = AguaL.heap last /\
    AguaL.step AguaCheckerSourceProgram (AguaL.exec AguaCheckerSourceProgram k)
      checkerAfterPreparation (AguaL.setLocs start [2%nat] [W 0]) = AguaL.Ok (signal,last) /\
    Traversal k (AguaL.setLocs start [2%nat] [W 0]) last (List.length (preparedDecls user)).

Lemma handoff_prepared input pins m count :
  Z.of_nat (List.length input) < halfModulus ->
  Handoff input pins m count -> PreparedTraversal input m count.
Proof.
  intros Size [First [_ [_ Small]]].
  assert (Marked : hd (W 0) [marker count] <> W 1).
  { cbn [hd]. intro Word.
    pose proof (proj1 (marker_spec _ Small)) as High. rewrite Word in High.
    assert (One : U (W 1) = 1) by (rewrite U_W, Z.mod_small; unfold wordModulus; lia).
    pose proof (U_range count). unfold halfModulus in *. lia. }
  destruct (prepared_frontend _ _ _ _ Size First Marked)
    as [_ (user & ParsedInput & records & k & sig & last & start & names & levels &
      lists & graph & persistent & scratch & handles & nh & lh & raw & ds &
      _ & _ & Fuel & Word & Heap & _ & _ & _ & _ & Rows & _ & _ & Rest)].
  exists user,levels,start,ds,k,sig,last.
  split; [exact ParsedInput|]. split; [exact Rows|]. split; [exact Fuel|].
  split; [exact Word|]. split; [exact Heap|]. split; [exact Rest|].
  exact (traversal k (AguaL.setLocs start [2%nat] [W 0]) sig last (List.length (preparedDecls user)) (proj1 Rows) Rest).
Qed.

Definition QueueAgreement input pins m count last :=
  (forall j, (j < Z.to_nat (U count))%nat -> AguaLPendingLoaded.GroupAt m j) <->
  (exists! queue,
    AguaLPendingDecode.PendR m queue /\
    Handoff input pins m count /\ PendingRun m count last /\
    forall j, (j < List.length queue)%nat ->
      AguaLPendingDecodedCalls.DecodedCall m j (nth j queue AguaLPendingDecode.defaultPending)).

Lemma queue_agreement input pins m count last :
  Handoff input pins m count -> PendingRun m count last ->
  QueueAgreement input pins m count last.
Proof.
  intros Hand Run. split.
  - intro Groups.
    destruct (proj2 (AguaLPendingLoaded.handoff_groups _ _ _ _ _ Hand Run) Groups)
      as (queue & Related & Unique).
    destruct (AguaLPendingDecodedCalls.decoded_calls _ _ _ _ Related
      (proj1 (proj2 (proj2 Hand))) Run) as [_ [_ Calls]].
    exists queue. split.
    + exact (conj Related (conj Hand (conj Run Calls))).
    + intros other [R _]. exact (Unique other R).
  - intros (queue & [Related _] & _).
    apply (proj1 (AguaLPendingLoaded.handoff_groups _ _ _ _ _ Hand Run)).
    exists queue. split; [exact Related|].
    intros other R. exact (AguaLPendingLoaded.unique_queue _ _ _ Related R).
Qed.

Definition Accepted base ip pp input pins d :=
  exists m count last, Handoff input pins m count /\ PreparedTraversal input m count /\
    PendingRun m count last /\ Checks m count last /\
    QueueAgreement input pins m count last /\
    MemRel (returnLayout base ip pp input pins) last (dmem d).

Lemma exact_result base ip pp input pins d :
  Z.of_nat (List.length input) < halfModulus ->
  Verdict base ip pp input pins d ->
  ((regs d RDX = W 0 /\ regs d RAX = checkerAccept) <->
   (regs d RDX <> W 1 /\ Accepted base ip pp input pins d)).
Proof.
  intros Size Report. split.
  - intros [Status Accept].
    destruct (machine_checks _ _ _ _ _ _ Report Status Accept)
      as (m & count & last & Hand & Pending & Trace & Memory).
    split; [rewrite Status; exact (proj1 AguaLDriverSuccess.driver_status_distinct)|]. exists m,count,last.
    exact (conj Hand (conj (handoff_prepared _ _ _ _ Size Hand) (conj Pending (conj Trace (conj (queue_agreement _ _ _ _ _ Hand Pending) Memory))))).
  - intros [Live (m & count & last & Hand & _ & Pending & _ & _)].
    apply (proj2 (proj1 Report)). split; [exact Live|].
    exists m,count,last. exact (conj Hand Pending).
Qed.

Theorem bytes_installation other value input pins target d :
  Z.of_nat (List.length input) + Z.of_nat (List.length pins) <= 64110976827376 ->
  let initial := mapped (checkerFileBytes other checkerText) 4194304 value
    (prepared input pins target d) in
  exists bound, forall bits, exists steps final rest,
    (steps <= bound)%nat /\
    drive numericExecute steps (State initial (W (1675062 + 4194304))) bits = Some (final,rest) /\
    CheckerReturn 4194304 heapBase heapSize inputBase (pinBase input) stackPointer
      input pins initial target final /\
    DriverOutcome initial target input pins final /\
    PhaseObservation input pins (machine final) /\
    Reply heapBase inputBase (pinBase input) input pins (machine final) /\
    Verdict heapBase inputBase (pinBase input) input pins (machine final) /\
    AguaLELFSourceRows.Observation heapBase inputBase (pinBase input) input pins (machine final) /\
    (AguaLELFSourceRows.Malformed input ->
      regs (machine final) RDX = W 1 \/
      (regs (machine final) RDX = W 0 /\ regs (machine final) RAX = W 1) \/
      (regs (machine final) RDX = W 2 /\ AguaLELFSourceRows.Early input pins (machine final))) /\
    ((regs (machine final) RDX = W 0 /\ regs (machine final) RAX = checkerAccept) <->
     (regs (machine final) RDX <> W 1 /\
      Accepted heapBase inputBase (pinBase input) input pins (machine final))).
Proof.
  intro Space.
  assert (Size : Z.of_nat (List.length input) < halfModulus) by (unfold halfModulus; lia).
  destruct (bytes_pending other value input pins target d Space) as [bound Run].
  exists bound. intro bits.
  destruct (Run bits) as (steps & final & rest & Limit & Exec & Return & Outcome & Phase & Heap & Report).
  exists steps,final,rest. split; [exact Limit|]. split; [exact Exec|].
  split; [exact Return|]. split; [exact Outcome|]. split; [exact Phase|].
  split; [exact Heap|]. split; [exact Report|].
  pose proof (AguaLELFSourceRows.observe _ _ _ _ _ _ (source_path input pins Size) Heap) as Obs.
  split; [exact Obs|]. split.
  - intro Bad. exact (AguaLELFSourceRows.malformed _ _ _ _ _ _ Bad Heap Obs).
  - exact (exact_result _ _ _ _ _ _ Size Report).
Qed.

End AguaLELFInstallation.
Print Assumptions AguaLELFInstallation.handoff_prepared.
Print Assumptions AguaLELFInstallation.queue_agreement.
Print Assumptions AguaLELFInstallation.bytes_installation.
