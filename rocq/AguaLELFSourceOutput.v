(** From the mapped main CALL to a requested output line. A single
    witness includes the checker return, branch, PLT state and the
    remaining choices. No source verdict is assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64NumericExecution
  X64CallHoare X64ELFMapping X64ELFMainCall X64PrintGuard X64OutputExecution
  X64OutputSteps X64OutputBytes X64OutputReturn
  AguaL AguaLDriverPhases AguaLDriverPhaseHeap AguaLNumericChecker
  AguaLPendingDriver AguaLProcessStatus AguaLCheckerImage AguaLELFChecker
  AguaLELFMainCall AguaLELFTailImage AguaLELFWholeImage AguaLELFOutput AguaLSourceOutput.
Import X64Words X64 X64ExecutionBound X64NumericExecution X64CallHoare
  X64ELFMapping X64ELFMainCall X64PrintGuard X64OutputExecution X64OutputSteps
  X64OutputBytes X64OutputReturn AguaLDriverPhases AguaLDriverPhaseHeap
  AguaLNumericChecker AguaLPendingDriver AguaLProcessStatus AguaLCheckerImage
  AguaLELFChecker AguaLELFMainCall AguaLELFTailImage AguaLELFWholeImage
  AguaLELFOutput AguaLSourceOutput.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFSourceOutput.

Local Opaque checkerText heapBase heapSize inputBase stackPointer prior filePins
  outputExecute numericExecute W phases phaseA sourceLine.

Definition AcceptRequest out :=
  regs (machine out) RDI = site 4194304 10639.

Lemma request_iff input pins final branch out l :
  Corresponds input pins 4194304 final branch out l ->
  (AcceptRequest out <-> regs final RDX <> W 1 /\ CompletedPending input pins).
Proof.
  intros [Cases [_ [_ Sent]]].
  pose proof (accept_pointer branch out l Sent) as Pointer.
  split.
  - intro Arg. pose proof (proj1 Pointer Arg) as Line.
    destruct Cases as [[_ Exhaust]|[Live [Same _]]].
    + rewrite Line in Exhaust. discriminate Exhaust.
    + split; [exact Live|]. apply (proj1 (source_accept_iff input pins)).
      exact (eq_trans (eq_sym Same) Line).
  - intros [Live Done]. apply (proj2 Pointer).
    destruct Cases as [[Resource _]|[_ [Same _]]].
    + exact (False_rect _ (Live Resource)).
    + exact (eq_trans Same (proj2 (source_accept_iff input pins) Done)).
Qed.

Definition Resumed out branch l :=
  forall resumed target choices, LibraryReturn 4194304 out resumed target ->
  exists m e tail, (m <= 4)%nat /\
    drive outputExecute m resumed choices = Some (State e target,tail) /\
    regs e RAX = W (statusOf l) /\
    regs e RSP = add (add (regs (machine branch) RSP) (W 8)) (W 8) /\
    dmem e = dmem (machine resumed).

Definition Observation input pins initial final branch out l :=
  CheckerReturn 4194304 heapBase heapSize inputBase (pinPointer 4194304) stackPointer
    input pins initial (returnPC 4194304) final /\
  Corresponds input pins 4194304 (machine final) (machine branch) out l /\
  (AcceptRequest out <-> regs (machine final) RDX <> W 1 /\ CompletedPending input pins) /\
  (pc branch = W (1499863 + 4194304) <-> AcceptRequest out) /\
  Resumed out branch l.

(** The predicate P may add information about the same states. This
    lets a later proof attach parser and installer facts without choosing
    a second execution. *)
Definition Execution image value input save d
    (P : data -> state -> state -> state -> line -> Prop) :=
  let before := prior image 4194304 value heapBase heapSize inputBase stackPointer input
    (framed stackPointer save d) in
  let initial := callState before (returnPC 4194304) in
  exists bound, forall bits, exists steps final rest branch n out last l,
    (steps <= bound)%nat /\ (n <= 25)%nat /\
    drive numericExecute (Datatypes.S steps) (State before (callPC 4194304)) bits =
      Some (final,rest) /\
    drive numericExecute (Datatypes.S steps+10+5) (State before (callPC 4194304)) bits =
      Some (branch,skip (skip rest)) /\
    drive outputExecute (Datatypes.S steps+10+5+n) (State before (callPC 4194304)) bits =
      Some (out,last) /\
    Observation input (filePins image) initial final branch out l /\
    P initial final branch out l.

Theorem extend image value input save d
    (P : data -> state -> state -> state -> line -> Prop) :
  OutputExecution image value input save d ->
  (forall initial final branch out l,
   Observation input (filePins image) initial final branch out l ->
   P initial final branch out l) ->
  Execution image value input save d P.
Proof.
  intros Run Extra. unfold OutputExecution, OutputFrom in Run. cbv beta zeta in Run.
  unfold Execution. cbv beta zeta. destruct Run as [bound All].
  exists bound. intro bits.
  destruct (All bits) as
    (steps & final & rest & branch & n & out & last &
      Bound & Cost & Check & Jump & Send & Taken & Return & _ & _ &
      Arg & Status & _ & _ & _ & Call & _ & _ & _ & _ & Resume).
  pose proof (checker_reply _ _ _ _ _ _ _ _ _ _ _ Return) as ReplyOK.
  destruct (classify_call _ _ _ _ _ _ _ _ _ ReplyOK Arg Status Call) as [l Result].
  pose proof (request_iff _ _ _ _ _ _ Result) as Request.
  pose proof (proj1 (proj2 (proj2 Result))) as Exit.
  assert (Finish : Resumed out branch l).
  { unfold Resumed. rewrite <- Exit. exact Resume. }
  assert (Agrees : pc branch = W (1499863 + 4194304) <-> AcceptRequest out).
  { split.
    - intro PC. exact (proj2 Request (proj1 Taken PC)).
    - intro Addr. exact (proj2 Taken (proj1 Request Addr)). }
  exists steps,final,rest,branch,n,out,last,l.
  split; [exact Bound|]. split; [exact Cost|]. split; [exact Check|].
  split; [exact Jump|]. split; [exact Send|].
  pose proof (conj Return (conj Result (conj Request (conj Agrees Finish)))) as Seen.
  split; [exact Seen|]. exact (Extra _ _ _ _ _ Seen).
Qed.

(** On every non-resource return, the PLT call is the one computed by
    evaluating the original source. Conversely, actual source exhaustion
    forces the dedicated resource call and status 3. *)
Theorem whole_source_output image value input save d :
  GuardFile image checkerText -> FileAt image 1495731 outputText ->
  Z.of_nat (List.length input) <= 64110976827376 ->
  (List.length save = 48)%nat ->
  Execution image value input save d
    (fun _ final branch out l =>
      (regs (machine final) RDX <> W 1 ->
        l = sourceLine input (filePins image) /\
        CallFor 4194304 (machine branch) out (sourceLine input (filePins image))) /\
      (phases input (filePins image) = AguaL.Error AguaL.OutOfFuel ->
        regs (machine final) RDX = W 1 /\ l = Exhausted /\ statusOf l = 3)).
Proof.
  intros FileOK Slice Space Saved.
  refine (extend image value input save d _
    (whole_output image value input save d FileOK Slice Space Saved) _).
  intros initial final branch out l [_ [Result _]]. split.
  - intro Live. pose proof (live_result _ _ _ _ _ _ _ Result Live) as Line.
    split; [exact Line|]. rewrite <- Line. exact (proj2 (proj2 (proj2 Result))).
  - intro Fuel. destruct (fuel_exhaustion _ _ _ _ _ _ _ Result Fuel) as [Exit Line].
    split; [exact Exit|]. split; [exact Line|]. rewrite Line. reflexivity.
Qed.

End AguaLELFSourceOutput.
Print Assumptions AguaLELFSourceOutput.whole_source_output.
