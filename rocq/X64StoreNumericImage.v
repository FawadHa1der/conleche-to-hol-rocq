(** Instantiate the simultaneous execution on the complete concrete
    table. GuardFits, including the top of the setup text, is already a
    consequence of ReaderInputs. All stores and the final three steps
    leave the stream untouched, even at intermediate successful cuts. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupGuardBytes
  X64SetupStoreBytes X64SetupStoreSequence X64SetupStoreDriver X64SetupTailBytes
  X64CheckerStoreImage X64CheckerStores X64CheckerEntry X64ExecutionBound
  X64NumericExecution X64AlignedPrefix X64GuardNumericRun X64GuardNumericABI
  X64GuardNumericSplit X64DriverRomBlock X64StoreNumericBytes X64StoreNumericRun
  X64StoreNumericTail AguaLAbiStores AguaLAbiStoreMemory AguaLAbiTail AguaCheckerTable.
Import X64Words X64 X64Memory X64SetupGuardBytes
  X64SetupStoreBytes X64SetupStoreSequence X64SetupStoreDriver X64SetupTailBytes
  X64CheckerStoreImage X64CheckerStores X64CheckerEntry X64ExecutionBound
  X64NumericExecution X64AlignedPrefix X64GuardNumericRun X64GuardNumericABI
  X64GuardNumericSplit X64DriverRomBlock X64StoreNumericBytes X64StoreNumericRun
  X64StoreNumericTail AguaLAbiStores AguaLAbiStoreMemory AguaLAbiTail.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64StoreNumericImage.
Local Opaque numericExecute tailExecute checkerTable checkerGroups abiVals
  sequenceBytes sequenceSteps Paired Aligned drive.

Definition storeCount := (10901 + 3)%nat.
Definition enterCount := (24 + storeCount)%nat.
Lemma enter_count : enterCount = 10928%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma checker_span b : GuardFits b -> Span b (guardPC b 39) (sequenceBytes checkerGroups).
Proof.
  intros [Lo Hi] i I.
  assert (Extent : Z.of_nat (List.length (sequenceBytes checkerGroups)) = 87904).
  { rewrite checker_store_extent. vm_compute. reflexivity. }
  apply Nat2Z.inj_lt in I. rewrite Extent in I.
  assert (At : offset (guardPC b 39) i = W (b + 1675498 + Z.of_nat 39 + Z.of_nat i)).
  { unfold offset. now rewrite guard_address, U_W, W_add_mod. }
  unfold InStores. rewrite At, U_W, Z.mod_small by lia. lia.
Qed.

Definition DescriptorState b d s :=
  pc s = enterPC b /\ exists stored,
    SetupStoresResult 0 (abiVals checkerTable) d stored /\
    machine s = setupEnterState stored.

Lemma paired_image b d :
  GuardFits b -> StoreInputs (State d (guardPC b 39)) ->
  Paired b storeCount (DescriptorState b d) (State d (guardPC b 39)).
Proof.
  intros Fits [Loaded [Apart Owned]].
  cbn [machine pc] in Loaded, Apart, Owned.
  unfold storeCount. rewrite <- checker_instruction_count.
  eapply paired_sequence; [exact checker_groups_match|apply abi_values_no_rax|
    exact (checker_span b Fits)|exact Loaded|exact Apart|exact Owned|].
  intros stored Result Tail. rewrite checker_tail_link in Tail |- *.
  apply paired_tail; [exact Fits|exact Tail|].
  split; [reflexivity|]. exists stored. exact (conj Result eq_refl).
Qed.

Theorem paired_reader b d target base size ip pp sp input pins extra :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  StoreInputs (storesStart b d target) ->
  Paired b storeCount (DescriptorState b (machine (storesStart b d target)))
    (storesStart b d target).
Proof.
  intros Inputs Stores.
  pose proof (reader_store_call b d target base size ip pp sp input pins extra Inputs) as C.
  exact (paired_image b (machine (storesStart b d target)) (ds_bias C) Stores).
Qed.

Theorem paired_complete b n Q s :
  Paired b n Q s -> exists t, Q t /\ forall bits,
    drive numericExecute n s bits = Some (t,bits) /\
    drive (tailExecute b) n s bits = Some (t,bits).
Proof.
  intro Path. pose proof (paired_aligned b n Q s Path) as Same.
  pose proof (aligned_drive (tailExecute b) (InStores b) n Q s Same) as Both.
  destruct (Both (fun _ => false)) as (t & rest & _ & LocalRun & Post).
  destruct (paired_prefix_bits b n Q s Path n _ t rest (Nat.le_refl n) LocalRun)
    as [_ Repeat].
  exists t. split; [exact Post|]. intro bits. split; [|exact (Repeat bits)].
  destruct (Both bits) as (u & more & Numeric & LocalBits & _).
  rewrite (Repeat bits) in LocalBits. injection LocalBits as A B. now subst u more.
Qed.
End X64StoreNumericImage.
