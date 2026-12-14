(** The thirteen instructions on the taken header-write path. After
    spilling zero to local 4, the checked store reloads its index from
    the actual stack. The table length and base are read after that write. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames X64CompilerBin
  X64PresizeBodyBytes X64PresizeGroups X64PresizeReads X64PresizeMemory X64PresizeState
  AguaL AguaLCompilerLeaf AguaLConsPresize AguaLPhysicalLayout AguaLPhysicalMemory.
Import X64Words X64 X64Proofs X64Memory X64MemoryFrames X64CompilerBin
  X64PresizeBodyBytes X64PresizeGroups X64PresizeReads X64PresizeMemory X64PresizeState
  AguaLCompilerLeaf AguaLConsPresize AguaLPhysicalLayout AguaLPhysicalMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64PresizeWrite.
Local Opaque totalRun presizeMem presizeGate.

Lemma stack32 d : addr d (slot RSP 32) = offset (regs d RSP) 32.
Proof.
  change (W (U (regs d RSP) + 32 + 0) = W (U (regs d RSP) + 32)).
  now rewrite Z.add_0_r.
Qed.

Definition indexSpill d :=
  setMem d (store 8 (dmem d) (offset (regs d RSP) 32) (U (W 0))).

Lemma write_index b g G m origin d n Q :
  GroupOps b g -> LayoutOk G -> Apart b G -> Ready b G m origin d ->
  (forall t, Ready b G m origin t -> regs t R12 = regs d R12 ->
    load 8 (dmem t) (offset (regs t RSP) 32) = Some (U (W 0)) ->
    totalRun b n Q (State t (groupPC b g 26))) ->
  totalRun b (2+n) Q (State d (groupPC b g 24)).
Proof.
  intros Ops Layout Safe Start Next.
  pose proof (pr_image _ _ _ _ _ Start) as Image.
  eapply (group_step b g _ _ d _ _ (gop24 _ _ Ops)); [exact Image|].
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  pose (e := setReg d RAX (W 0)).
  assert (Keep : Ready b G m origin e).
  { apply (ready_unchanged b G m origin d e Start). constructor; reflexivity. }
  destruct (ready_spill b G m origin e Layout Safe Keep) as [Owned Post].
  eapply (group_step b g _ _ e _ _ (gop25 _ _ Ops)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64. cbn [writeRM]. rewrite stack32.
  apply writeMem_wp. split; [exact Owned|].
  exact (Next (indexSpill e) Post eq_refl
    (@load_store_word (dmem e) (offset (regs e RSP) 32) (W 0))).
Qed.

Definition deltaState d x :=
  let v := sub x (W 8) in
  setReg (setFlags (setReg d RAX x) (subFlags x (W 8) v)) RAX v.

Lemma prepare_header b g d x n Q :
  GroupOps b g -> TotalImage b (dmem d) -> regs d R12 = x ->
  load 8 (dmem d) (offset (regs d RSP) 32) = Some (U (W 0)) ->
  (forall t, Unchanged d t -> regs t RAX = W 0 -> regs t RCX = W 0 ->
    regs t RDX = evalBin BSub x (W 8) ->
    totalRun b n Q (State t (groupPC b g 32))) ->
  totalRun b (6+n) Q (State d (groupPC b g 26)).
Proof.
  intros Ops Image Value Read Next.
  eapply (group_step b g _ _ d _ _ (gop26 _ _ Ops)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64, Value. cbn [All].
  eapply (group_step b g _ _ _ _ _ (gop27 _ _ Ops)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (group_step b g _ _ (deltaState d x) _ _ (gop28 _ _ Ops)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  pose (r := setReg (deltaState d x) RDX (sub x (W 8))).
  eapply (group_step b g _ _ r _ _ (gop29 _ _ Ops)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (W 0)).
  split; [rewrite stack32; exact Read|]. rewrite W_U, writeReg64. cbn [All].
  eapply (group_step b g _ _ _ _ _ (gop30 _ _ Ops)); [exact Image|].
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply (group_step b g _ _ _ _ _ (gop31 _ _ Ops)); [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp All]. intro af. rewrite writeReg64.
  cbn [All]. apply Next; [constructor| | |]; reflexivity.
Qed.

Lemma store_checked b g G m origin d x n Q :
  GroupOps b g -> LayoutOk G -> Apart b G -> Ready b G m origin d ->
  PresizeSlot G (gArray g) (gLen g) (gBase g) -> presizeOK m (gArray g) x = true ->
  regs d RAX = W 0 -> regs d RCX = W 0 -> regs d RDX = evalBin BSub x (W 8) ->
  (forall t, Ready b G (presizeMem m (gArray g) x) origin t ->
    totalRun b n Q (State t (groupPC b g 37))) ->
  totalRun b (5+n) Q (State d (groupPC b g 32)).
Proof.
  intros Ops Layout Safe Start Slot OK Index Tier Word Next.
  pose proof (pr_image _ _ _ _ _ Start) as Image.
  pose proof (pr_mem _ _ _ _ _ Start) as Memory.
  pose proof (pr_r15 _ _ _ _ _ Start) as Table.
  pose (len := AguaL.len64 m (AguaL.tier0 (gArray g))).
  assert (Positive : 0 < U len).
  { apply (presize_positive m (gArray g) x).
    unfold presizeOK in OK. now apply andb_true_iff in OK as [Gate _]. }
  eapply (group_step b g _ _ d _ _ (gop32 _ _ Ops)); [exact Image|].
  cbn [interp]. rewrite readReg64, Index. cbn [readOp readRM].
  apply readMem_wp. exists (U len). split.
  { exact (presize_length G m d _ _ _ Memory Slot Table Tier). }
  rewrite W_U. cbn [All].
  pose (e := setFlags d (subFlags (W 0) len (sub (W 0) len))).
  assert (Pass : test CAE (status e) = false).
  { unfold e. cbn [status setFlags]. rewrite cmp_unsigned_above_equal.
    change (negb (0 <? U len) = false). rewrite (proj2 (Z.ltb_lt _ _) Positive). reflexivity. }
  eapply (group_step b g _ _ e _ _ (gop33 _ _ Ops)); [exact Image|].
  cbn [interp]. rewrite Pass. cbn [All].
  eapply (group_step b g _ _ e _ _ (gop34 _ _ Ops)); [exact Image|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (headerBase G (gArray g))). split.
  { exact (presize_base G m e _ _ _ Memory Slot Table Tier). }
  rewrite W_U, writeReg64. cbn [All].
  pose (u := setReg e RCX (headerBase G (gArray g))).
  assert (Keep : Ready b G m origin u).
  { apply (ready_unchanged b G m origin d u Start). constructor; reflexivity. }
  destruct (ready_store b G m origin u _ _ _ x Layout Safe Keep Slot OK) as [Owned After].
  eapply (group_step b g _ _ u _ _ (gop35 _ _ Ops)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64. cbn [writeRM].
  rewrite (presize_store_address u (headerBase G (gArray g)) eq_refl Index).
  apply writeMem_wp. split; [exact Owned|].
  change (regs u RDX = evalBin BSub x (W 8)) in Word. rewrite Word.
  pose (v := headerWrite G u (gArray g) (evalBin BSub x (W 8))).
  eapply (group_step b g _ _ v _ _ (gop36 _ _ Ops)); [exact (pr_image _ _ _ _ _ After)|].
  cbn [interp All]. rewrite (gexit _ _ Ops). exact (Next v After).
Qed.

Theorem write_run b g G m origin d x n Q :
  GroupOps b g -> LayoutOk G -> Apart b G -> Ready b G m origin d ->
  PresizeSlot G (gArray g) (gLen g) (gBase g) -> presizeOK m (gArray g) x = true ->
  regs d R12 = x ->
  (forall t, Ready b G (presizeMem m (gArray g) x) origin t ->
    totalRun b n Q (State t (groupPC b g 37))) ->
  totalRun b (13+n) Q (State d (groupPC b g 24)).
Proof.
  intros Ops Layout Safe Start Slot OK Value Next.
  apply (write_index b g G m origin d (11+n)%nat Q Ops Layout Safe Start).
  intros t Keep Reg Read.
  apply (prepare_header b g t x (5+n)%nat Q Ops (pr_image _ _ _ _ _ Keep)
    (eq_trans Reg Value) Read).
  intros u Frame Index Tier Word.
  exact (store_checked b g G m origin u x n Q Ops Layout Safe
    (ready_unchanged b G m origin t u Keep Frame) Slot OK Index Tier Word Next).
Qed.
End X64PresizeWrite.
Print Assumptions X64PresizeWrite.write_run.
