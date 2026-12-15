(** The ELF witness specializes the driver at ca_start. It covers both
    caller buffers and arbitrary scalar choices. Successful results other
    than the distinguished one have a parsed and prepared first phase.
    If any chunking of those bytes fails to parse, only a resource exit,
    a direct one, or an error from phase A can be reported. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import Frontend ExportFastDriver X64Words X64
  X64ExecutionBound X64NumericExecution X64ELFMapping X64ELFCall X64ELFContent
  AguaL AguaLPhysicalMemory AguaLStatementContract AguaLDriverSuccess
  AguaCheckerDriverAcceptance AguaLFrontAllFileFast AguaLDriverPhases
  AguaLDriverPreparedPins AguaLDriverSourceRows AguaLDriverPhaseHeap
  AguaLCheckerImage AguaLNumericChecker AguaLCheckerABIResult AguaLELFChecker.
Import ListNotations X64Words X64 X64ExecutionBound X64NumericExecution
  X64ELFMapping X64ELFCall X64ELFContent AguaLPhysicalMemory AguaLStatementContract
  AguaLDriverSuccess AguaLFrontAllFileFast AguaLDriverPhases AguaLDriverPreparedPins
  AguaLDriverSourceRows AguaLDriverPhaseHeap AguaLCheckerImage AguaLNumericChecker
  AguaLCheckerABIResult AguaLELFChecker.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFSourceRows.

Local Opaque phaseA phaseB phases checkerText heapBase heapSize stackPointer
  ExportFastDriver.parseChunks.

Definition Ready input pins vs m :=
  phaseA input pins = AguaL.Ok (vs,m) /\
  hd (W 0) vs <> W 1 /\
  PreparedFirst input pins [hd (W 0) vs] m /\
  FrontendRun input vs m.

Definition Continuation input pins r :=
  exists vs m, Ready input pins vs m /\
    ((U (hd (W 0) vs) < halfModulus /\ r = AguaL.Ok (vs,m)) \/
     (halfModulus <= U (hd (W 0) vs) /\
       r = phaseB (sub (hd (W 0) vs) (W halfModulus)) m)).

Lemma continued input pins values final :
  SourcePath input pins (AguaL.Ok (values,final)) ->
  hd (W 0) values <> W 1 ->
  Continuation input pins (AguaL.Ok (values,final)).
Proof.
  intros [[e [_ Bad]]|[(vs & m & _ & One & Same)|
    (vs & m & First & Active & Prep & Front & Next)]] Different.
  - discriminate.
  - injection Same as Eq _. subst vs. contradiction.
  - exists vs,m. split; [|exact Next].
    exact (conj First (conj Active (conj Prep Front))).
Qed.

Lemma failed input pins e :
  SourcePath input pins (AguaL.Error e) ->
  phaseA input pins = AguaL.Error e \/
  exists vs m, Ready input pins vs m /\ halfModulus <= U (hd (W 0) vs) /\
    phaseB (sub (hd (W 0) vs) (W halfModulus)) m = AguaL.Error e.
Proof.
  intros [[f [First Same]]|[(vs & m & _ & _ & Bad)|
    (vs & m & First & Active & Prep & Front & [[_ Bad]|[Marked Second]])]].
  - left. exact (eq_trans First (eq_sym Same)).
  - discriminate.
  - discriminate.
  - right. exists vs,m. split; [|exact (conj Marked (eq_sym Second))].
    exact (conj First (conj Active (conj Prep Front))).
Qed.

Definition Successful base ip pp input pins d :=
  exists values final, phases input pins = AguaL.Ok (values,final) /\
    regs d RAX = hd (W 0) values /\
    MemRel (returnLayout base ip pp input pins) final (dmem d) /\
    Continuation input pins (AguaL.Ok (values,final)).

Definition Early input pins d :=
  exists e, phaseA input pins = AguaL.Error e /\ e <> AguaL.OutOfFuel /\
    regs d RAX = errorCode e.

Definition Late input pins d :=
  exists vs m, Ready input pins vs m /\ halfModulus <= U (hd (W 0) vs) /\
    exists e, phaseB (sub (hd (W 0) vs) (W halfModulus)) m = AguaL.Error e /\
      e <> AguaL.OutOfFuel /\ regs d RAX = errorCode e.

Definition Observation base ip pp input pins d :=
  (regs d RDX = W 0 -> regs d RAX <> W 1 -> Successful base ip pp input pins d) /\
  (regs d RDX = W 2 -> Early input pins d \/ Late input pins d).

Theorem observe base ip pp input pins d :
  SourcePath input pins (phases input pins) ->
  Reply base ip pp input pins d ->
  Observation base ip pp input pins d.
Proof.
  intros Path ReplyNow. split.
  - intros Status Other.
    destruct ReplyNow as [Decline|[[Ok (values & final & Run & Word & Live)]|[Error _]]].
    + exfalso. exact ((proj1 driver_status_distinct) (eq_trans (eq_sym Status) Decline)).
    + exists values,final. split; [exact Run|]. split; [exact Word|]. split; [exact Live|].
      rewrite Run in Path. apply (continued _ _ _ _ Path). rewrite <- Word. exact Other.
    + exfalso. exact ((proj2 driver_status_distinct) (eq_trans (eq_sym Status) Error)).
  - intro Status.
    destruct ReplyNow as [Decline|[[Ok _]|[_ (e & Run & Live & Word)]]].
    + rewrite Status in Decline. apply (f_equal U) in Decline. vm_compute in Decline. discriminate.
    + exfalso. exact ((proj2 driver_status_distinct) (eq_trans (eq_sym Ok) Status)).
    + rewrite Run in Path.
      destruct (failed _ _ _ Path) as [First|(vs & m & Prep & Marked & Second)].
      * left. exists e. exact (conj First (conj Live Word)).
      * right. exists vs,m. split; [exact Prep|]. split; [exact Marked|].
        exists e. exact (conj Second (conj Live Word)).
Qed.

Local Lemma accept_distinct : checkerAccept <> W 1.
Proof. intro E. apply (f_equal U) in E. vm_compute in E. discriminate. Qed.

Corollary accepted base ip pp input pins d :
  Observation base ip pp input pins d ->
  regs d RDX = W 0 -> regs d RAX = checkerAccept ->
  Successful base ip pp input pins d.
Proof.
  intros [Observe _] Status Accept. apply (Observe Status).
  rewrite Accept. exact accept_distinct.
Qed.

Definition Malformed input :=
  exists chunks reason, concatBytes chunks = octets input /\
    ExportFastDriver.parseChunks chunks = inl reason.

Lemma malformed_no_ready input pins vs m :
  Malformed input -> Ready input pins vs m -> False.
Proof.
  intros (chunks & reason & Bytes & Failed)
    [_ [_ [_ (user & [_ [_ Parsed]] & _)]]].
  rewrite (Parsed chunks Bytes) in Failed. discriminate.
Qed.

Corollary malformed_no_accept base ip pp input pins d :
  Malformed input ->
  Observation base ip pp input pins d ->
  regs d RDX = W 0 -> regs d RAX <> checkerAccept.
Proof.
  intros Bad Observed Status Accept.
  destruct (accepted _ _ _ _ _ _ Observed Status Accept)
    as (values & final & _ & _ & _ & vs & m & Front & _).
  exact (malformed_no_ready _ _ _ _ Bad Front).
Qed.

Theorem malformed input pins d base ip pp :
  Malformed input ->
  Reply base ip pp input pins d ->
  Observation base ip pp input pins d ->
  regs d RDX = W 1 \/
  (regs d RDX = W 0 /\ regs d RAX = W 1) \/
  (regs d RDX = W 2 /\ Early input pins d).
Proof.
  intros Bad [Decline|[[Status _]|[Status _]]] [Success Failure].
  - left. exact Decline.
  - right. left. split; [exact Status|].
    destruct (X64Words.eqb (regs d RAX) (W 1)) eqn:One.
    + exact (proj1 (X64Words.eqb_spec _ _) One).
    + destruct (Success Status (proj1 (X64Words.eqb_false _ _) One))
        as (values & final & _ & _ & _ & vs & m & Front & _).
      exfalso. exact (malformed_no_ready _ _ _ _ Bad Front).
  - right. right. split; [exact Status|].
    destruct (Failure Status) as [EarlyRun|(vs & m & Front & _)]; [exact EarlyRun|].
    exfalso. exact (malformed_no_ready _ _ _ _ Bad Front).
Qed.

Theorem bytes_source_rows other value input pins target d :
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
    Observation heapBase inputBase (pinBase input) input pins (machine final).
Proof.
  intro Space.
  assert (Small : Z.of_nat (List.length input) < halfModulus).
  { unfold halfModulus. lia. }
  destruct (bytes_phase_heap other value input pins target d Space) as [bound Run].
  exists bound. intro bits.
  destruct (Run bits) as (steps & final & rest & Limit & Exec & Return & Outcome & Phase & ReplyNow).
  exists steps,final,rest. split; [exact Limit|]. split; [exact Exec|].
  split; [exact Return|]. split; [exact Outcome|]. split; [exact Phase|].
  split; [exact ReplyNow|].
  exact (observe _ _ _ _ _ _ (source_path input pins Small) ReplyNow).
Qed.

End AguaLELFSourceRows.
Print Assumptions AguaLELFSourceRows.accepted.
Print Assumptions AguaLELFSourceRows.malformed_no_accept.
Print Assumptions AguaLELFSourceRows.malformed.
Print Assumptions AguaLELFSourceRows.bytes_source_rows.
