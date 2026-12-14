(** Execute all 186 capacity guards in emitted order using the loaded
    descriptor table and the actual displacements and branch targets. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes AguaLTable AguaLCapacityWords AguaLCapacity
  AguaLCheckLoadedCapacity AguaCheckerTable AguaCheckerCapacityStage
  X64LoadedCapCheck X64CapBodyGroups X64CheckerCapGroups X64CapBodyBytes
  X64CapGroupRun X64CapTailRun.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes
  AguaLCapacityWords AguaLCapacity AguaLCheckLoadedCapacity X64LoadedCapCheck
  X64CapBodyGroups X64CheckerCapGroups X64CapBodyBytes X64CapGroupRun X64CapTailRun.
Open Scope nat_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64CapGuardsRun.
Local Opaque checkerTable checkerCapacitySlots checkerCapGroups binaryLength.

Lemma guards_preserved d e ss :
  dmem e = dmem d -> regs e R15 = regs d R15 ->
  Forall (guardReady d) ss -> Forall (guardReady e) ss.
Proof.
  intros Mem Table Ready. apply Forall_forall. intros s InList.
  destruct (proj1 (Forall_forall _ _) Ready s InList) as [Read Pass].
  split; [|exact Pass]. unfold lengthRead.
  rewrite (tail_read_frame d e _ Mem Table). exact Read.
Qed.

Lemma group_table d e : Preserved d e -> regs e R15 = regs d R15.
Proof.
  intro Frame. apply (same_registers d e Frame); discriminate.
Qed.

Lemma groups_success b n Q gs off ss d :
  groupsMatch checkerTable off gs ss ->
  BytesAt (dmem d) (bodyPC b off) (groupImage gs) ->
  Forall (guardReady d) ss ->
  (forall e, Preserved d e ->
    bodyRun b n Q (State e (bodyPC b (off + List.length (groupImage gs))))) ->
  bodyRun b (groupCount gs + n) Q (State d (bodyPC b off)).
Proof.
  revert off ss d. induction gs as [|g gs IH]; intros off [|s ss] d Match Loaded Ready Next;
    cbn [groupsMatch] in Match; try contradiction.
  - rewrite Nat.add_0_r in Next. apply Next. constructor; reflexivity.
  - destruct Match as [Head Tail]. apply Forall_cons_iff in Ready.
    destruct Ready as [[Read Pass] More].
    destruct (bytes_split _ _ (groupBytes g) (groupImage gs) Loaded) as [First Rest].
    rewrite group_bytes_width, body_shift in Rest.
    cbn [groupCount]. rewrite <- Nat.add_assoc.
    eapply (group_success b _ _ _ d g (binaryLength (capacityArray s))).
    + exact (slot_series b checkerTable off g s _ Head First).
    + unfold groupRead. rewrite (sm_disp _ _ _ _ Head). exact Read.
    + rewrite (sm_cons _ _ _ _ Head). exact Pass.
    + intros e Frame. rewrite body_shift. eapply (IH _ ss e).
      * exact Tail.
      * rewrite (same_memory d e Frame). exact Rest.
      * exact (guards_preserved d e ss (same_memory d e Frame) (group_table d e Frame) More).
      * intros f Keep. cbn [groupImage] in Next.
        rewrite List.length_app, group_bytes_width, Nat.add_assoc in Next.
        exact (Next f (preserve_trans d e f Frame Keep)).
Qed.

Lemma checker_groups_success b n Q d :
  BytesAt (dmem d) (bodyPC b 4) (groupImage checkerCapGroups) ->
  Forall (guardReady d) checkerCapacitySlots ->
  (forall e, Preserved d e -> bodyRun b n Q (State e (bodyPC b 6453))) ->
  bodyRun b (943+n) Q (State d (bodyPC b 4)).
Proof.
  intros Loaded Ready Next.
  pose proof (groups_success b n Q _ _ _ d checker_groups_match Loaded Ready) as Run.
  rewrite checker_groups_end, checker_groups_steps in Run. exact (Run Next).
Qed.

Theorem cap_guards_success b n Q d :
  BytesAt (dmem d) (bodyPC b 4) (groupImage checkerCapGroups) ->
  BytesAt (dmem d) (bodyPC b 6453) capTailBytes ->
  Forall (guardReady d) checkerCapacitySlots ->
  Forall (fun a => lengthRead d a (binaryLength a)) tails ->
  (forall e, Preserved d e -> bodyRun b n Q (State e (bodyPC b 6594))) ->
  bodyRun b (963+n) Q (State d (bodyPC b 4)).
Proof.
  intros Groups Tail Ready Reads Next.
  apply (checker_groups_success b (20+n) Q d Groups Ready). intros e Frame.
  apply (cap_tail_success b n Q e).
  - rewrite (same_memory d e Frame). exact Tail.
  - exact (tail_reads_preserved d e (same_memory d e Frame) (group_table d e Frame) Reads).
  - intros f Keep. exact (Next f (preserve_trans d e f Frame Keep)).
Qed.
End X64CapGuardsRun.
Print Assumptions X64CapGuardsRun.cap_guards_success.
