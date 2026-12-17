(** Execute all 181 capacity slots by induction over the authenticated
    group list. AND visits Undefined AF in both executions. Its two
    continuations have identical read, compare and branch obligations.
    The five remaining guards use the same frame. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool
  Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64SetupStoreBytes X64CheckACapBytes AguaLCompilerLeaf AguaLHeapView
  AguaLCapacityWords AguaLCapacity AguaLCheckLoadedCapacity
  AguaCheckerTable AguaCheckerCapacityStage X64LoadedCapCheck X64CapBodyGroups
  X64CheckerCapGroups X64CapBodyBytes X64CapGroupRun X64CapTailRun X64CapGuardsRun
  X64CapNumericSeries X64CapNumericGroups.
Import ListNotations X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64SetupStoreBytes X64CheckACapBytes AguaLCompilerLeaf AguaLHeapView
  AguaLCapacityWords AguaLCapacity AguaLCheckLoadedCapacity X64LoadedCapCheck
  X64CapBodyGroups X64CheckerCapGroups X64CapBodyBytes X64CapGroupRun X64CapTailRun
  X64CapGuardsRun X64CapNumericSeries X64CapNumericGroups.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64CapNumericGuards.
Local Opaque checkerTable checkerCapacitySlots checkerCapGroups binaryLength BodyTrace.

Local Ltac advance code :=
  let tail := fresh "tail" in
  pose proof (joint_tail _ _ _ _ _ _ code) as tail;
  eapply joint_step; [exact (joint_head _ _ _ _ _ _ code)|];
  clear code; rename tail into code; cbn [interp].

Local Ltac preserve_registers :=
  constructor; [reflexivity|reflexivity|];
  intros r A B C; cbn [setReg setFlags regs]; now repeat rewrite putReg_other by assumption.

Lemma aligned_finish_group b p n Q d origin g w :
  JointSeries b p [(JumpIf CBE "ca_abort",6%nat)] (dmem d) ->
  status d = guardFlags g w ->
  capacityWordTest (subtract18 g) w = false -> Preserved origin d ->
  (forall e, Preserved origin e -> BodyTrace b n Q (State e (offset p 6))) ->
  BodyTrace b (Datatypes.S n) Q (State d p).
Proof.
  intros Code Flags Pass Frame Next. advance Code.
  rewrite Flags, guard_decision, Pass. exact (Next d Frame).
Qed.

Lemma aligned_group_success b p n Q d g w :
  JointSeries b p (groupInstructions g) (dmem d) -> groupRead d g w ->
  capacityWordTest (subtract18 g) w = false ->
  (forall e, Preserved d e -> BodyTrace b n Q (State e (offset p (groupWidth g)))) ->
  BodyTrace b (groupSteps g + n) Q (State d p).
Proof.
  intros Code Read Pass Next.
  destruct g as [high cons disp rel]. destruct high, cons.
  all: unfold groupInstructions, operandInstructions in Code;
    cbn [groupSteps groupWidth highTier subtract18 disp32 List.app Nat.add] in Code, Next |- *.
  all: advance Code; cbn [readOp]; rewrite writeReg64; cbn [All].
  all: advance Code; cbn [readOp]; rewrite writeReg64; cbn [All].
  1,2: advance Code; cbn [readOp]; rewrite writeReg64; cbn [All].
  1,2: advance Code; rewrite readReg64; cbn [readOp All]; intro af; rewrite writeReg64; cbn [All].
  1,2: advance Code; cbn [readOp readRM]; apply readMem_wp; exists (U w);
    split; [rewrite scaled_tier by reflexivity; exact Read|rewrite W_U, writeReg64; cbn [All]].
  3,4: unfold groupRead in Read; cbn [disp32 highTier] in Read; rewrite Z.add_0_r in Read.
  3: advance Code; cbn [readOp readRM]; apply readMem_wp; exists (U w);
    split; [exact Read|rewrite W_U, writeReg64; cbn [All]].
  1,3: advance Code; cbn [readOp]; rewrite readReg64, writeReg64; cbn [All].
  1-3: advance Code; rewrite readReg64; cbn [readOp]; rewrite readReg64; cbn [All].
  4: advance Code; rewrite readReg64; cbn [readOp readRM]; apply readMem_wp;
    exists (U w); split; [exact Read|rewrite W_U; cbn [All]].
  all: eapply aligned_finish_group with (origin:=d); [exact Code| |exact Pass|preserve_registers|].
  all: try reflexivity.
  all: intros e Frame; rewrite !offset_add; exact (Next e Frame).
Qed.
Lemma aligned_finish_tail b p n Q d origin cc :
  JointSeries b p [(JumpIf cc "ca_abort",6%nat)] (dmem d) ->
  test cc (status d) = false -> Preserved origin d ->
  (forall e, Preserved origin e -> BodyTrace b n Q (State e (offset p 6))) ->
  BodyTrace b (Datatypes.S n) Q (State d p).
Proof.
  intros Code Test Frame Next. advance Code. rewrite Test. exact (Next d Frame).
Qed.

Lemma aligned_immediate_success b p n Q origin d z value width cc w :
  Preserved origin d -> JointSeries b p (immediateGuard z value width cc) (dmem origin) ->
  tailRead origin z w -> test cc (subFlags w (W value) (sub w (W value))) = false ->
  (forall e, Preserved origin e -> BodyTrace b n Q (State e (offset p (7+width+6)))) ->
  BodyTrace b (3+n) Q (State d p).
Proof.
  intros Frame Code Read Test Next.
  rewrite <- (same_memory origin d Frame) in Code.
  pose proof (preserve_tail_read origin d z w Frame Read) as Current.
  unfold immediateGuard in Code. advance Code. cbn [readOp]. rewrite writeReg64. cbn [All].
  advance Code. cbn [readRM]. apply readMem_wp. exists (U w). split; [exact Current|].
  rewrite W_U. cbn [readOp All].
  eapply aligned_finish_tail with (origin:=origin); [exact Code|exact Test| |].
  - eapply preserve_trans; [exact Frame|preserve_registers].
  - intros e Keep. rewrite !offset_add. exact (Next e Keep).
Qed.

Lemma aligned_pool_success b p n Q origin d (high : bool) :
  Preserved origin d -> JointSeries b p (poolGuard high) (dmem origin) ->
  tailRead origin (if high then 1504 else 1496) (W 4294967296) ->
  (forall e, Preserved origin e ->
    BodyTrace b n Q (State e (offset p (if high then 45 else 30)))) ->
  BodyTrace b ((if high then 7 else 4) + n)%nat Q (State d p).
Proof.
  intros Frame Code Read Next.
  rewrite <- (same_memory origin d Frame) in Code.
  pose proof (preserve_tail_read origin d _ _ Frame Read) as Current.
  destruct high.
  all: unfold poolGuard, operandInstructions in Code;
    cbn [List.app Nat.add] in Code, Current, Next |- *.
  all: advance Code; cbn [readOp]; rewrite writeReg64; cbn [All].
  all: advance Code; cbn [readOp]; rewrite writeReg64; cbn [All].
  1: advance Code; cbn [readOp]; rewrite writeReg64; cbn [All].
  1: advance Code; rewrite readReg64; cbn [readOp All]; intro af; rewrite writeReg64; cbn [All].
  1: advance Code; cbn [readOp readRM]; apply readMem_wp; exists (U (W 4294967296));
    split; [rewrite scaled_tier by reflexivity; exact Current|rewrite W_U, writeReg64; cbn [All]].
  1: advance Code; rewrite readReg64; cbn [readOp]; rewrite readReg64; cbn [All].
  2: advance Code; rewrite readReg64; cbn [readOp readRM]; apply readMem_wp;
    exists (U (W 4294967296)); split; [exact Current|rewrite W_U; cbn [All]].
  all: eapply aligned_finish_tail with (origin:=origin);
    [exact Code| |eapply preserve_trans; [exact Frame|preserve_registers]|].
  all: try (change (test CBE (subFlags (W 1099511627776) (W 4294967296)
      (sub (W 1099511627776) (W 4294967296))) = false);
    rewrite cbe_compare; reflexivity).
  all: intros e Keep; rewrite !offset_add; exact (Next e Keep).
Qed.

Theorem aligned_cap_tail_success b n Q d :
  Located b (dmem d) (bodyPC b 6453) capTailBytes ->
  Forall (fun a => lengthRead d a (binaryLength a)) tails ->
  (forall e, Preserved d e -> BodyTrace b n Q (State e (bodyPC b 6594))) ->
  BodyTrace b (20+n) Q (State d (bodyPC b 6453)).
Proof.
  intros Loaded Reads Next.
  destruct (cap_tail_joint b _ Loaded) as [S1 [S2 [S3 [S4 S5]]]].
  destruct (cap_tail_reads d Reads) as [R1 [R2 [R3 [R4 R5]]]].
  assert (Self : Preserved d d) by (constructor; reflexivity).
  eapply (aligned_immediate_success b _ (17+n)%nat Q d d 2936 256 11 CB (W 256));
    [exact Self|exact S1|exact R1|rewrite cmp_unsigned_below; reflexivity|].
  intros e F1. rewrite body_shift.
  eapply (aligned_immediate_success b _ (14+n)%nat Q d e 2424 0 8 CE (W 4294967296));
    [exact F1|exact S2|exact R2|cbn [test]; rewrite sub_zero_equal; reflexivity|].
  intros f F2. rewrite body_shift.
  eapply (aligned_immediate_success b _ (11+n)%nat Q d f 2432 0 8 CE (W 4294967296));
    [exact F2|exact S3|exact R3|cbn [test]; rewrite sub_zero_equal; reflexivity|].
  intros g F3. rewrite body_shift.
  eapply (aligned_pool_success b _ (7+n)%nat Q d g false); [exact F3|exact S4|exact R4|].
  intros h F4. rewrite body_shift.
  eapply (aligned_pool_success b _ n Q d h true); [exact F4|exact S5|exact R5|].
  intros i F5. rewrite body_shift. exact (Next i F5).
Qed.

Open Scope nat_scope.
Lemma aligned_groups_success b n Q gs off ss d :
  groupsMatch checkerTable off gs ss ->
  Located b (dmem d) (bodyPC b off) (groupImage gs) ->
  Forall (guardReady d) ss ->
  (forall e, Preserved d e ->
    BodyTrace b n Q (State e (bodyPC b (off + List.length (groupImage gs))))) ->
  BodyTrace b (groupCount gs + n) Q (State d (bodyPC b off)).
Proof.
  revert off ss d. induction gs as [|g gs IH]; intros off [|s ss] d Match Loaded Ready Next;
    cbn [groupsMatch] in Match; try contradiction.
  - rewrite Nat.add_0_r in Next. apply Next. constructor; reflexivity.
  - destruct Match as [Head Tail]. apply Forall_cons_iff in Ready.
    destruct Ready as [[Read Pass] More].
    destruct (located_split _ _ _ (groupBytes g) (groupImage gs) Loaded) as [First Rest].
    rewrite group_bytes_width, body_shift in Rest.
    cbn [groupCount]. rewrite <- Nat.add_assoc.
    eapply (aligned_group_success b _ _ _ d g (binaryLength (capacityArray s))).
    + exact (slot_joint b checkerTable off g s _ Head First).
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

Lemma aligned_checker_groups_success b n Q d :
  Located b (dmem d) (bodyPC b 4) (groupImage checkerCapGroups) ->
  Forall (guardReady d) checkerCapacitySlots ->
  (forall e, Preserved d e -> BodyTrace b n Q (State e (bodyPC b 6453))) ->
  BodyTrace b (943+n) Q (State d (bodyPC b 4)).
Proof.
  intros Loaded Ready Next.
  pose proof (aligned_groups_success b n Q _ _ _ d checker_groups_match Loaded Ready) as Run.
  rewrite checker_groups_end, checker_groups_steps in Run. exact (Run Next).
Qed.

Theorem aligned_cap_guards_success b n Q d :
  Located b (dmem d) (bodyPC b 4) (groupImage checkerCapGroups) ->
  Located b (dmem d) (bodyPC b 6453) capTailBytes ->
  Forall (guardReady d) checkerCapacitySlots ->
  Forall (fun a => lengthRead d a (binaryLength a)) tails ->
  (forall e, Preserved d e -> BodyTrace b n Q (State e (bodyPC b 6594))) ->
  BodyTrace b (963+n) Q (State d (bodyPC b 4)).
Proof.
  intros Groups Tail Ready Reads Next.
  apply (aligned_checker_groups_success b (20+n) Q d Groups Ready). intros e Frame.
  apply (aligned_cap_tail_success b n Q e).
  - rewrite (same_memory d e Frame). exact Tail.
  - exact (tail_reads_preserved d e (same_memory d e Frame) (group_table d e Frame) Reads).
  - intros f Keep. exact (Next f (preserve_trans d e f Frame Keep)).
Qed.
End X64CapNumericGuards.
