(** Connect an actual branch at the return of the CHECKER call to the
    parser, prepared table, individual installer accesses and pending
    checks. All statements refer to the same execution of numericExecute. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64CallHoare X64ELFMainCall
  X64ExecutionBound X64NumericExecution X64PrintGuard AguaL AguaLAbiLayout
  AguaLNumericChecker AguaLDriverPhaseHeap AguaLDriverSourceRows
  AguaLCheckerImage AguaLELFChecker AguaLELFMainCall AguaLELFTailImage
  AguaLELFGuardImage AguaLELFVerdict AguaLELFInstallation AguaLELFSourceRows
  AguaLELFPending AguaCheckerDriverAcceptance AguaLPendingDriver
  AguaLPendingMarker AguaLPendingPhaseB AguaLPendingChecks AguaLPhysicalMemory
  AguaLPreparedSourceRows AguaLInstallSourceRows AguaLFrontAllFileFast.
Import ListNotations X64Words X64 X64CallHoare X64ELFMainCall X64ExecutionBound
  X64NumericExecution X64PrintGuard AguaLAbiLayout AguaLNumericChecker
  AguaLDriverPhaseHeap AguaLDriverSourceRows AguaLCheckerImage AguaLELFChecker
  AguaLELFMainCall AguaLELFTailImage AguaLELFGuardImage AguaLELFVerdict
  AguaLELFInstallation AguaLELFPending AguaLPendingDriver AguaLPendingMarker
  AguaLPendingPhaseB AguaLPendingChecks AguaLPhysicalMemory
  AguaLPreparedSourceRows AguaLInstallSourceRows AguaLFrontAllFileFast.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFInstallBranch.

Local Opaque U W marker abiFuelM checkerText prior heapBase heapSize stackPointer
  inputBase pinPointer preparedDecls numericExecute.

Definition InstalledReads input m count :=
  exists user levels start raw k signal last,
    Parsed input user /\ SourceRows user levels (AguaL.heap start) raw /\
    abiFuelM = Datatypes.S k /\ [marker count] = AguaL.retVal signal /\ m = AguaL.heap last /\
    Reads k (AguaL.setLocs start [2%nat] [W 0]) last user levels raw.

Lemma installed_reads input m count :
  PreparedTraversal input m count -> InstalledReads input m count.
Proof.
  intros (user & levels & start & raw & k & sig & last &
    Parse & Rows & Fuel & Word & Heap & _ & Trace).
  exists user,levels,start,raw,k,sig,last.
  split; [exact Parse|]. split; [exact Rows|]. split; [exact Fuel|].
  split; [exact Word|]. split; [exact Heap|].
  exact (source_reads user levels raw k (AguaL.setLocs start [2%nat] [W 0]) last Rows Trace).
Qed.

Definition AcceptedRun input pins d :=
  exists m count last, Handoff input pins m count /\ InstalledReads input m count /\
    PendingRun m count last /\ Checks m count last /\
    QueueAgreement input pins m count last /\
    MemRel (returnLayout heapBase inputBase (pinPointer 4194304) input pins) last (dmem d).

Definition BranchReport input pins final branch :=
  let d := machine final in
  (pc branch = W (1499863 + 4194304) <->
    regs d RDX <> W 1 /\ AcceptedRun input pins d) /\
  (AguaLELFSourceRows.Malformed input ->
    pc branch = W (1499827 + 4194304) /\
    (regs d RDX = W 1 \/
     (regs d RDX = W 0 /\ regs d RAX = W 1) \/
     (regs d RDX = W 2 /\ AguaLELFSourceRows.Early input pins d))).

Theorem report input pins initial final branch :
  Z.of_nat (List.length input) < halfModulus ->
  CheckerReturn 4194304 heapBase heapSize inputBase (pinPointer 4194304) stackPointer
    input pins initial (returnPC 4194304) final ->
  (pc branch = W (1499863 + 4194304) <->
    regs (machine final) RDX <> W 1 /\ CompletedPending input pins) ->
  (pc branch <> W (1499863 + 4194304) -> pc branch = W (1499827 + 4194304)) ->
  BranchReport input pins final branch.
Proof.
  intros Small Return Take Other.
  pose proof (register_accept _ _ _ _ _ _ _ _ _ _ _ Return) as Registers.
  pose proof (verdict _ _ _ _ _ _ _ _ _ _ _ Return) as Result.
  split.
  - split.
    + intro PC.
      destruct (proj1 (exact_result _ _ _ _ _ _ Small Result)
        (proj2 Registers (proj1 Take PC))) as
        [Live (m & count & last & Hand & Prepared & Run & Trace & Queue & Memory)].
      split; [exact Live|]. exists m,count,last.
      exact (conj Hand (conj (installed_reads _ _ _ Prepared)
        (conj Run (conj Trace (conj Queue Memory))))).
    + intros [Live (m & count & last & Hand & _ & Run & _)].
      apply (proj2 Take). split; [exact Live|].
      exists m,count,last. exact (conj Hand Run).
  - intro Bad.
    pose proof (checker_reply _ _ _ _ _ _ _ _ _ _ _ Return) as Reply.
    pose proof (AguaLELFSourceRows.observe _ _ _ _ _ _ (source_path _ _ Small) Reply) as Obs.
    split.
    + apply Other. intro PC.
      destruct (proj2 Registers (proj1 Take PC)) as [Ok Word].
      exact (AguaLELFSourceRows.malformed_no_accept _ _ _ _ _ _ Bad Obs Ok Word).
    + exact (AguaLELFSourceRows.malformed _ _ _ _ _ _ Bad Reply Obs).
Qed.

Theorem main_installation other value input pins save gap d :
  Z.of_nat (List.length input) <= 64110976827376 ->
  Z.of_nat (List.length pins) = 1441908 ->
  (List.length save = 48)%nat ->
  Z.of_nat (List.length gap) = 731 ->
  let image := guardBytes other checkerText pins gap in
  let before := prior image 4194304 value heapBase heapSize inputBase stackPointer input
    (framed stackPointer save d) in
  let initial := callState before (returnPC 4194304) in
  exists bound, forall bits, exists steps final rest branch,
    (steps <= bound)%nat /\
    drive numericExecute (Datatypes.S steps) (State before (callPC 4194304)) bits =
      Some (final,rest) /\
    drive numericExecute (Datatypes.S steps + 10 + 5) (State before (callPC 4194304)) bits =
      Some (branch,skip (skip rest)) /\
    CheckerReturn 4194304 heapBase heapSize inputBase (pinPointer 4194304) stackPointer
      input pins initial (returnPC 4194304) final /\
    BranchReport input pins final branch.
Proof.
  intros Space Length Saved Width image before initial.
  assert (Small : Z.of_nat (List.length input) < halfModulus) by (unfold halfModulus; lia).
  destruct (main_guard_status other value input pins save gap d Space Length Saved Width)
    as [bound Run].
  exists bound. intro bits.
  destruct (Run bits) as (steps & final & rest & after & branch & Limit & First & _ &
    Last & Take & Other & _ & _ & _ & _ & _ & _ & Return & _).
  exists steps,final,rest,branch.
  split; [exact Limit|]. split; [exact First|]. split; [exact Last|].
  split; [exact Return|]. exact (report input pins initial final branch Small Return Take Other).
Qed.

End AguaLELFInstallBranch.
Print Assumptions AguaLELFInstallBranch.main_installation.
