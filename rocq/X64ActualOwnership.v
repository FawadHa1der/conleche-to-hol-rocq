(** A successful numeric prefix preserves every owned byte. The proof
    follows choose itself, including Undefined nodes and their suffix.
    The phase-B ABI may therefore reuse the original ownership without
    a new zero-memory hypothesis. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryOwnership X64Ownership X64SetupStoreBytes
  X64NumericDecode X64ExecutionBound X64NumericExecution X64DriverEntryBytes
  X64ReplyChoice X64ReplyRoute AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiCall AguaLAbiSequentialCall AguaLDriverFirstReturned
  AguaLDriverBranches AguaLDriverBranchFrame AguaLDriverSavedWords
  AguaLDriverSecondCall AguaLDriverSecondMemory
  AguaCheckerTable AguaCheckerAbi.
Import ListNotations X64Words X64 X64Memory X64MemoryOwnership X64Ownership X64SetupStoreBytes
  X64NumericDecode X64ExecutionBound X64NumericExecution X64DriverEntryBytes
  X64ReplyChoice X64ReplyRoute AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLAbiLayout AguaLAbiCall AguaLAbiSequentialCall AguaLDriverFirstReturned
  AguaLDriverBranches AguaLDriverBranchFrame AguaLDriverSavedWords
  AguaLDriverSecondCall AguaLDriverSecondMemory.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ActualOwnership.

Lemma chosen_weak (Q : state -> Prop) (e : effect state) :
  WeakAll Q e -> forall bits t rest, choose e bits = Some (t,rest) -> Q t.
Proof.
  induction e as [u| |p n k IH|p n k IH|p q k IH|
    m p n k IH|m p n v k IH|k IH]; cbn [choose WeakAll].
  - intros At bits t rest Selected. injection Selected as Equal _. subst t. exact At.
  - intros _ bits t rest Bad. discriminate.
  - exact IH.
  - exact IH.
  - exact IH.
  - intros _ bits t rest Bad. discriminate.
  - intros _ bits t rest Bad. discriminate.
  - intros Both bits t rest Chosen.
    exact (IH (bits 0%nat) (Both _) (fun i => bits (Datatypes.S i)) t rest Chosen).
Qed.

Lemma numeric_keeps s :
  WeakAll (fun t => Keeps (machine s) (machine t)) (numericExecute s).
Proof.
  unfold numericExecute.
  destruct (numericDecode (pc s) (currentBytes (dmem (machine s)) (pc s) 15))
    as [[op width]|]; [|exact I].
  cbn [WeakAll]. apply interp_keeps; cbn [WeakAll machine]; auto.
Qed.

Theorem drive_keeps n : forall start bits last rest,
  drive numericExecute n start bits = Some (last,rest) ->
  Keeps (machine start) (machine last).
Proof.
  induction n as [|n IH]; intros start bits last rest Trace.
  - cbn [drive] in Trace. injection Trace as Eq _. subst last. apply keeps_refl.
  - cbn [drive] in Trace.
    destruct (choose (numericExecute start) bits) as [[next more]|] eqn:Head;
      [|discriminate].
    exact (@keeps_trans (machine start) (machine next) (machine last)
      (chosen_weak _ _ (numeric_keeps start) bits next more Head)
      (IH next more last rest Trace)).
Qed.

Local Opaque checkerTable Nat.pow abiNeed.
Lemma driver_frame b base sp original target d :
  FirstFrame b base sp original target d -> Keeps original d ->
  DriverPreserved checkerTable base sp original target d.
Proof.
  intros [SP Base BX V12 V13 V14 BP _ Words _] Own. constructor; assumption.
Qed.

Theorem phase_b_call b base size ip pp sp input pins original target d m :
  AbiCall base size ip pp sp input pins target original ->
  (drvNeed checkerTable <= size)%nat ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  LayoutOk G -> FirstFrame b base sp original target d -> Keeps original d ->
  MemRel G m (dmem d) ->
  DriverPreserved checkerTable base sp original target (tested d) /\
  SeqCall checkerTable base size sp (donePC b) (second b d) /\
  MemRel G m (dmem (second b d)) /\
  DriverWords checkerTable base (regs original R15) target (dmem (second b d)).
Proof.
  intros Call Need G Layout Frame Own Heap.
  pose proof (driver_frame b base sp original target d Frame Own) as First.
  pose proof (driver_marker_preserved _ _ _ _ _ _ (driver_status_preserved _ _ _ _ _ _ First)) as Kept.
  pose proof (driver_preserved_stack _ _ _ _ _ _ Kept) as SP.
  pose proof (driver_preserved_base _ _ _ _ _ _ Kept) as Base.
  split; [exact Kept|].
  split.
  - exact (driver_second_call checkerTable base size ip pp sp input pins target original
      (tested d) (donePC b) checker_abi_table_valid Call Need
      (driver_preserved_ownership _ _ _ _ _ _ Kept) SP Base).
  - assert (Memory : MemRel G m (dmem (tested d))).
    { unfold tested. rewrite driver_marker_memory, driver_status_memory. exact Heap. }
    split.
    + exact (driver_second_heap checkerTable base size ip pp sp input pins target original
        (tested d) (donePC b) m checker_abi_table_valid Call Need Layout Memory SP).
    + exact (driver_second_saved checkerTable base size ip pp sp input pins target original
        (tested d) (donePC b) Call Need SP (driver_preserved_words _ _ _ _ _ _ Kept)).
Qed.
End X64ActualOwnership.
