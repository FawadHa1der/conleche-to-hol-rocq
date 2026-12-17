(** Both updates fetch each instruction from the current memory.
    The first writes zero to stack local four. Only the checked, reloaded
    index and the new descriptor read are used by the final header write. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames X64CompilerBin
  X64PresizeBodyBytes X64PresizeGroups X64PresizeReads X64PresizeMemory X64PresizeState
  X64PresizeLimits X64PresizeGate X64PresizeWrite X64PresizeUpdate
  X64PresizeNumericBytes X64PresizeNumericGroups X64PresizeNumericGate
  AguaL AguaLCompilerLeaf AguaLConsPresize AguaLPhysicalLayout AguaLPhysicalMemory.
Import X64Words X64 X64Proofs X64Memory X64MemoryFrames X64CompilerBin
  X64PresizeBodyBytes X64PresizeGroups X64PresizeReads X64PresizeMemory X64PresizeState
  X64PresizeLimits X64PresizeGate X64PresizeWrite X64PresizeUpdate
  X64PresizeNumericBytes X64PresizeNumericGroups X64PresizeNumericGate
  AguaLCompilerLeaf AguaLConsPresize AguaLPhysicalLayout AguaLPhysicalMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64PresizeNumericWrite.
Local Opaque TotalPath presizeMem presizeGate.

Lemma paired_write_index b g G m origin d n Q :
  PairedGroup b g -> LayoutOk G -> Apart b G -> Ready b G m origin d ->
  (forall t, Ready b G m origin t -> regs t R12 = regs d R12 ->
    load 8 (dmem t) (offset (regs t RSP) 32) = Some (U (W 0)) ->
    TotalPath b n Q (State t (groupPC b g 26))) ->
  TotalPath b (2+n) Q (State d (groupPC b g 24)).
Proof.
  intros Ops Layout Safe Start Next.
  pose proof (pr_image _ _ _ _ _ Start) as Image.
  eapply (paired_group_step b g _ _ d _ _ (jop24 _ _ Ops)); [exact Image|].
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  pose (e := setReg d RAX (W 0)).
  assert (Keep : Ready b G m origin e).
  { apply (ready_unchanged b G m origin d e Start). constructor; reflexivity. }
  destruct (ready_spill b G m origin e Layout Safe Keep) as [Owned Post].
  eapply (paired_group_step b g _ _ e _ _ (jop25 _ _ Ops)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64. cbn [writeRM]. rewrite stack32.
  apply writeMem_wp. split; [exact Owned|].
  exact (Next (indexSpill e) Post eq_refl
    (@load_store_word (dmem e) (offset (regs e RSP) 32) (W 0))).
Qed.

Lemma paired_prepare_header b g d x n Q :
  PairedGroup b g -> TotalImage b (dmem d) -> regs d R12 = x ->
  load 8 (dmem d) (offset (regs d RSP) 32) = Some (U (W 0)) ->
  (forall t, Unchanged d t -> regs t RAX = W 0 -> regs t RCX = W 0 ->
    regs t RDX = evalBin BSub x (W 8) ->
    TotalPath b n Q (State t (groupPC b g 32))) ->
  TotalPath b (6+n) Q (State d (groupPC b g 26)).
Proof.
  intros Ops Image Value Read Next.
  eapply (paired_group_step b g _ _ d _ _ (jop26 _ _ Ops)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64, Value. cbn [All].
  eapply (paired_group_step b g _ _ _ _ _ (jop27 _ _ Ops)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (paired_group_step b g _ _ (deltaState d x) _ _ (jop28 _ _ Ops)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  pose (r := setReg (deltaState d x) RDX (sub x (W 8))).
  eapply (paired_group_step b g _ _ r _ _ (jop29 _ _ Ops)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (W 0)).
  split; [rewrite stack32; exact Read|]. rewrite W_U, writeReg64. cbn [All].
  eapply (paired_group_step b g _ _ _ _ _ (jop30 _ _ Ops)); [exact Image|].
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply (paired_group_step b g _ _ _ _ _ (jop31 _ _ Ops)); [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp All]. intro af. rewrite writeReg64.
  cbn [All]. apply Next; [constructor| | |]; reflexivity.
Qed.

Lemma paired_store_checked b g G m origin d x n Q :
  PairedGroup b g -> LayoutOk G -> Apart b G -> Ready b G m origin d ->
  PresizeSlot G (gArray g) (gLen g) (gBase g) -> presizeOK m (gArray g) x = true ->
  regs d RAX = W 0 -> regs d RCX = W 0 -> regs d RDX = evalBin BSub x (W 8) ->
  (forall t, Ready b G (presizeMem m (gArray g) x) origin t ->
    TotalPath b n Q (State t (groupPC b g 37))) ->
  TotalPath b (5+n) Q (State d (groupPC b g 32)).
Proof.
  intros Ops Layout Safe Start Slot OK Index Tier Word Next.
  pose proof (pr_image _ _ _ _ _ Start) as Image.
  pose proof (pr_mem _ _ _ _ _ Start) as Memory.
  pose proof (pr_r15 _ _ _ _ _ Start) as Table.
  pose (len := AguaL.len64 m (AguaL.tier0 (gArray g))).
  assert (Positive : 0 < U len).
  { apply (presize_positive m (gArray g) x).
    unfold presizeOK in OK. now apply andb_true_iff in OK as [Gate _]. }
  eapply (paired_group_step b g _ _ d _ _ (jop32 _ _ Ops)); [exact Image|].
  cbn [interp]. rewrite readReg64, Index. cbn [readOp readRM].
  apply readMem_wp. exists (U len). split.
  { exact (presize_length G m d _ _ _ Memory Slot Table Tier). }
  rewrite W_U. cbn [All].
  pose (e := setFlags d (subFlags (W 0) len (sub (W 0) len))).
  assert (Pass : test CAE (status e) = false).
  { unfold e. cbn [status setFlags]. rewrite cmp_unsigned_above_equal.
    change (negb (0 <? U len) = false). rewrite (proj2 (Z.ltb_lt _ _) Positive). reflexivity. }
  eapply (paired_group_step b g _ _ e _ _ (jop33 _ _ Ops)); [exact Image|].
  cbn [interp]. rewrite Pass. cbn [All].
  eapply (paired_group_step b g _ _ e _ _ (jop34 _ _ Ops)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (headerBase G (gArray g))). split.
  { exact (presize_base G m e _ _ _ Memory Slot Table Tier). }
  rewrite W_U, writeReg64. cbn [All].
  pose (u := setReg e RCX (headerBase G (gArray g))).
  assert (Keep : Ready b G m origin u).
  { apply (ready_unchanged b G m origin d u Start). constructor; reflexivity. }
  destruct (ready_store b G m origin u _ _ _ x Layout Safe Keep Slot OK) as [Owned After].
  eapply (paired_group_step b g _ _ u _ _ (jop35 _ _ Ops)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64. cbn [writeRM].
  rewrite (presize_store_address u (headerBase G (gArray g)) eq_refl Index).
  apply writeMem_wp. split; [exact Owned|].
  change (regs u RDX = evalBin BSub x (W 8)) in Word. rewrite Word.
  pose (v := headerWrite G u (gArray g) (evalBin BSub x (W 8))).
  eapply (paired_group_step b g _ _ v _ _ (jop36 _ _ Ops)); [exact (pr_image _ _ _ _ _ After)|].
  cbn [interp All]. rewrite (paired_gexit _ _ Ops). exact (Next v After).
Qed.

Theorem paired_write_run b g G m origin d x n Q :
  PairedGroup b g -> LayoutOk G -> Apart b G -> Ready b G m origin d ->
  PresizeSlot G (gArray g) (gLen g) (gBase g) -> presizeOK m (gArray g) x = true ->
  regs d R12 = x ->
  (forall t, Ready b G (presizeMem m (gArray g) x) origin t ->
    TotalPath b n Q (State t (groupPC b g 37))) ->
  TotalPath b (13+n) Q (State d (groupPC b g 24)).
Proof.
  intros Ops Layout Safe Start Slot OK Value Next.
  apply (paired_write_index b g G m origin d (11+n)%nat Q Ops Layout Safe Start).
  intros t Keep Reg Read.
  apply (paired_prepare_header b g t x (5+n)%nat Q Ops (pr_image _ _ _ _ _ Keep)
    (eq_trans Reg Value) Read).
  intros u Frame Index Tier Word.
  exact (paired_store_checked b g G m origin u x n Q Ops Layout Safe
    (ready_unchanged b G m origin t u Keep Frame) Slot OK Index Tier Word Next).
Qed.

Open Scope nat_scope.
Local Transparent presizeMem presizeGate.
Local Opaque U W evalBin AguaL.len64.

Theorem paired_update_run b g G m origin d x n Q :
  PairedGroup b g -> LayoutOk G -> Apart b G -> Ready b G m origin d ->
  PresizeSlot G (gArray g) (gLen g) (gBase g) -> regs d RBX = x ->
  (forall t, Ready b G (presizeMem m (gArray g) x) origin t ->
    TotalPath b n Q (State t (groupPC b g 38))) ->
  TotalPath b (updateSteps m (gArray g) x + n) Q (State d (groupPC b g 0)).
Proof.
  intros Ops Layout Safe Start Slot Val Next.
  assert (Last : forall t, Ready b G (presizeMem m (gArray g) x) origin t ->
      TotalPath b (1+n) Q (State t (groupPC b g 37))).
  { intros t ReadyT.
    eapply (paired_group_step b g n Q t _ _ (jop37 _ _ Ops));
      [exact (pr_image _ _ _ _ _ ReadyT)|].
    cbn [interp readOp]. rewrite writeReg64. cbn [All].
    apply Next. eapply ready_unchanged; [exact ReadyT|constructor; reflexivity]. }
  unfold updateSteps. rewrite <- !Nat.add_assoc.
  apply (paired_limit_run b g d x _ Q Ops (pr_image _ _ _ _ _ Start) Val).
  intros t Keep R.
  pose proof (ready_unchanged b G m origin d t Start Keep) as T.
  unfold restCost. destruct (fits x) eqn:Fit.
  - rewrite <- Nat.add_assoc.
    apply (paired_gate_run b g G m t x _ Q Ops (pr_image _ _ _ _ _ T)
      (pr_mem _ _ _ _ _ T) Slot (pr_r15 _ _ _ _ _ T) R Fit).
    intros u Frame Value.
    pose proof (ready_unchanged b G m origin t u T Frame) as E.
    unfold writeCost. destruct (presizeOK m (gArray g) x) eqn:OK.
    + exact (paired_write_run b g G m origin u x (1+n) Q Ops Layout Safe E Slot OK Value Last).
    + apply Last. unfold presizeMem. now rewrite OK.
  - apply Last. now rewrite (skip_amount m (gArray g) x Fit).
Qed.

End X64PresizeNumericWrite.
