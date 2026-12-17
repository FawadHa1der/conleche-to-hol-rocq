(** Split the original bounded drive, retaining both stream tails. A
    caller may have supplied a target inside the checker text. Even in
    that case we classify any early terminal and keep its actual drive. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64DeclineBytes X64DriverModeBytes
  X64SetupGuardBytes X64SetupStoreBytes X64SetupStoreSequence X64SetupStoreDriver
  X64SetupTailBytes X64CheckerStoreImage X64CheckerStores X64ExecutionBound
  X64NumericExecution X64AlignedPrefix X64GuardNumericBytes X64GuardNumericRun
  X64GuardNumericABI X64DriverRomBlock AguaLAbiStores AguaLAbiStoreMemory
  AguaCheckerTable.
Import X64Words X64 X64DeclineBytes X64DriverModeBytes
  X64SetupGuardBytes X64SetupStoreBytes X64SetupStoreSequence X64SetupStoreDriver
  X64SetupTailBytes X64CheckerStoreImage X64CheckerStores X64ExecutionBound
  X64NumericExecution X64AlignedPrefix X64GuardNumericBytes X64GuardNumericRun
  X64GuardNumericABI X64DriverRomBlock AguaLAbiStores AguaLAbiStoreMemory.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64GuardNumericSplit.
Local Opaque drive numericExecute guardExecute checkerTable checkerGroups
  storesStart abiVals sequenceBytes.

Definition StoreInputs s :=
  BytesAt (dmem (machine s)) (pc s) (sequenceBytes checkerGroups ++ tailBytes) /\
  StoresApart (machine s) (pc s) 0 checkerGroups tailBytes /\
  SetupOwned 0 (abiVals checkerTable) (machine s).

Lemma store_inputs b d target base size ip pp sp input pins extra bits t mid :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  drive (guardExecute b) 24 (State d (imagePC b 0)) bits = Some (t,mid) ->
  StoreInputs t.
Proof.
  intros Inputs Trace.
  pose proof (reader_store_call b d target base size ip pp sp input pins extra Inputs) as C.
  pose proof (actual_driver_store_inputs b d target checkerTable 8 base size ip pp sp
    input pins checkerGroups tailBytes C checker_groups_match) as Run.
  destruct (guard_post_drive b 24 _ (State d (imagePC b 0)) Run bits t mid Trace)
    as (u & _ & At & _ & Rest).
  subst t. exact Rest.
Qed.

Lemma early_inside b target :
  GuardFits b -> EarlyPC b target -> 1500476+b <= U target < 2633170+b.
Proof.
  intros [Low High] [(i & I & ->)|[(i & I & ->)|(i & I & ->)]].
  - unfold imagePC, startVirtual. rewrite U_W, Z.mod_small by lia. lia.
  - rewrite mode_address, U_W, Z.mod_small by lia. lia.
  - rewrite guard_address, U_W, Z.mod_small by lia. lia.
Qed.

Definition SplitAtStores b d target bits steps terminal rest mid :=
  drive numericExecute 24 (State d (W (1675062+b))) bits = Some (storesStart b d target,mid) /\
  drive (guardExecute b) 24 (State d (imagePC b 0)) bits = Some (storesStart b d target,mid) /\
  ((steps < 24)%nat /\ EarlyPC b target /\ 1500476+b <= U target < 2633170+b /\
     drive (guardExecute b) steps (State d (imagePC b 0)) bits = Some (terminal,rest) \/
   exists k, steps = (24+k)%nat /\
     drive numericExecute k (storesStart b d target) mid = Some (terminal,rest)).

Theorem split_guard b d target base size ip pp sp input pins extra bits steps terminal rest :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  drive numericExecute steps (State d (W (1675062+b))) bits = Some (terminal,rest) ->
  pc terminal = target ->
  exists mid, SplitAtStores b d target bits steps terminal rest mid.
Proof.
  intros Inputs Run PC.
  destruct (reader_guard_drive b d target base size ip pp sp input pins extra Inputs bits)
    as (mid & Numeric & Guard).
  exists mid. split; [exact Numeric|]. split; [exact Guard|].
  pose proof (reader_alignment b d target base size ip pp sp input pins extra Inputs) as AlignedRun.
  rewrite external_pc in Run, Numeric.
  destruct (aligned_split (guardExecute b) (EarlyPC b) 24 (eq (storesStart b d target))
    (State d (imagePC b 0)) AlignedRun steps bits terminal rest Run)
    as [[Short [Here Trace]]|(k & t & next & Count & First & _ & _ & Last)].
  - left. rewrite PC in Here. split; [exact Short|]. split; [exact Here|]. split; [|exact Trace].
    exact (early_inside b target (ds_bias (reader_store_call b d target base size ip pp sp
      input pins extra Inputs)) Here).
  - right. rewrite Numeric in First. injection First as StateEq StreamEq. subst t next.
    exists k. exact (conj Count Last).
Qed.

Lemma outside_continues b d target bits steps terminal rest mid :
  SplitAtStores b d target bits steps terminal rest mid ->
  (U target < 1500476+b \/ 2633170+b <= U target) ->
  exists k, steps = (24+k)%nat /\
    drive numericExecute k (storesStart b d target) mid = Some (terminal,rest).
Proof.
  intros [_ [_ [[_ [_ [Inside _]]]|Rest]]] Outside; [lia|exact Rest].
Qed.
End X64GuardNumericSplit.
