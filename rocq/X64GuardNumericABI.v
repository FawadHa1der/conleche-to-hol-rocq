(** Obtain the numeric and decoded guard executions at the concrete
    reader ABI. The reached state is fixed, including memory after the
    four writes and the signed-comparison flags. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Abi X64DeclineBytes X64DeclineUnified
  X64DriverEntryBytes X64DriverModeBytes X64DriverModeAbi X64SetupGuardBytes
  X64SetupStoreBytes X64SetupStoreSequence X64SetupStoreDriver X64SetupTailBytes
  X64CheckerStoreImage X64CheckerSetup X64RomNamesBytes X64DriverRomBlock
  X64ExecutionBound X64NumericExecution X64AlignedPrefix X64GuardNumericBytes
  X64GuardNumericRun AguaLAbiLayout AguaLAbiCall AguaCheckerTable AguaCheckerAbi.
Import X64Words X64 X64Abi X64DeclineBytes X64DeclineUnified
  X64DriverEntryBytes X64DriverModeBytes X64DriverModeAbi X64SetupGuardBytes
  X64SetupStoreBytes X64SetupStoreSequence X64SetupStoreDriver X64SetupTailBytes
  X64CheckerStoreImage X64CheckerSetup X64RomNamesBytes X64DriverRomBlock
  X64ExecutionBound X64NumericExecution X64AlignedPrefix X64GuardNumericBytes
  X64GuardNumericRun AguaLAbiLayout AguaLAbiCall.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64GuardNumericABI.
Local Opaque checkerTable checkerGroups sequenceBytes abiNeed numericExecute guardExecute.

Lemma external_pc b : W (1675062+b) = imagePC b 0.
Proof. unfold imagePC, startVirtual. f_equal. lia. Qed.

Lemma reader_store_call b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  DriverStoreCall b d target checkerTable 8 base size ip pp sp input pins checkerGroups tailBytes.
Proof.
  intros (Call & Size & Input & Pins & Fits & Code & Mode & Guard & Stores & Placement & _).
  rewrite <- checker_entry_size in Size. apply Nat2Z.inj_le in Size.
  assert (Bound : GuardFits b) by (unfold RomNamesFits in Fits; unfold GuardFits; lia).
  constructor; [exact Call|exact Size|exact Input|exact Pins|exact checker_abi_table_valid|
    exact checker_allocation|exact checker_mode_offset|exact checker_mode_valid|
    exact Bound|exact Code|exact Mode|exact Guard|exact Stores|exact Placement].
Qed.

Theorem reader_alignment b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  Checked b 24 (eq (storesStart b d target)) (State d (imagePC b 0)).
Proof.
  intro Inputs.
  pose proof (reader_store_call b d target base size ip pp sp input pins extra Inputs) as C.
  destruct (prefix_frames C) as [Prefix Guard].
  destruct (abi_entry_frames b d target checkerTable 8 base size ip pp sp input pins
    (ds_call C) (ds_size C) (ds_amount C) (ds_offset C) Prefix) as [Large [Entry Frame]].
  assert (Limit : (abiNeed checkerTable <= size)%nat).
  { pose proof (ds_size C) as Need. unfold drvNeed in Need. lia. }
  destruct (abi_call_fits checkerTable base size ip pp sp input pins target d
    (ds_table C) (ds_call C) Limit (ds_input C) (ds_pins C)) as [_ [Input Pins]].
  exact (aligned_guard b d target (ds_bias C) (ds_entry C) (ds_mode C) (ds_guard C)
    Guard Large Entry Frame Input Pins).
Qed.

Lemma guard_post_drive b n Q s :
  guardRun b n Q s -> forall bits t rest,
    drive (guardExecute b) n s bits = Some (t,rest) -> Q t.
Proof.
  revert s. induction n as [|n IH]; intros s Path bits t rest Run.
  - cbn [drive] in Run. injection Run as A B. subst t. exact Path.
  - change (All (guardRun b n Q) (guardExecute b s)) in Path.
    destruct (proj1 (choose_spec _ _) Path bits) as (v & mid & Step & Tail).
    cbn [drive] in Run. rewrite Step in Run. exact (IH v Tail mid t rest Run).
Qed.

Theorem reader_guard_drive b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  forall bits, exists mid,
    drive numericExecute 24 (State d (W (1675062+b))) bits =
      Some (storesStart b d target,mid) /\
    drive (guardExecute b) 24 (State d (imagePC b 0)) bits =
      Some (storesStart b d target,mid).
Proof.
  intros Inputs bits. rewrite external_pc.
  pose proof (reader_alignment b d target base size ip pp sp input pins extra Inputs) as AlignedRun.
  destruct (aligned_drive (guardExecute b) (EarlyPC b) 24 (eq (storesStart b d target))
    (State d (imagePC b 0)) AlignedRun bits) as (t & mid & Numeric & Guard & Equal).
  subst t. exists mid. exact (conj Numeric Guard).
Qed.
End X64GuardNumericABI.
