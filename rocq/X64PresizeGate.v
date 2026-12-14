(** The wrapping double plus two is compared with the live array length.
    Only a successful JA fallthrough permits the second descriptor load
    and the read of word zero. Both tier selections quantify over AF. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64CompilerBin
  X64PresizeBodyBytes X64PresizeGroups X64PresizeReads X64PresizeLimits
  AguaL AguaLConsPresize AguaLPhysicalLayout AguaLPhysicalMemory.
Import X64Words X64 X64Proofs X64CompilerBin X64PresizeBodyBytes
  X64PresizeGroups X64PresizeReads X64PresizeLimits AguaLConsPresize
  AguaLPhysicalLayout AguaLPhysicalMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64PresizeGate.

Definition gateCost m a x := if presizeGate m a x then 14%nat else 8%nat.

Definition required x := evalBin BAdd (evalBin BMul x (W 2)) (W 2).

Lemma gate_size m a x : fits x = true ->
  presizeGate m a x =
  AguaL.evalCmp AguaL.Ule (required x) (AguaL.len64 m (AguaL.tier0 a)).
Proof.
  unfold fits. rewrite !andb_true_iff. intros [Mask [Low High]].
  unfold presizeGate. now rewrite Mask, Low, High.
Qed.

Lemma above_fails_ule x y :
  test CA (subFlags x y (sub x y)) = negb (AguaL.evalCmp AguaL.Ule x y).
Proof.
  cbn [test AguaL.evalCmp]. rewrite sub_carry_unsigned, sub_zero_equal.
  apply Bool.eq_true_iff_eq.
  rewrite andb_true_iff, !negb_true_iff, Z.ltb_ge, Z.eqb_neq, Z.leb_gt. lia.
Qed.

Lemma gate_arithmetic b g d x k Q :
  GroupOps b g -> TotalImage b (dmem d) -> regs d R12 = x ->
  (forall t, Unchanged d t -> regs t R12 = x -> regs t RAX = required x ->
    totalRun b k Q (State t (groupPC b g 13))) ->
  totalRun b (3+k) Q (State d (groupPC b g 10)).
Proof.
  intros Ops Image Value Next. subst x.
  eapply (group_step b g _ _ d _ _ (gop10 b g Ops)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (group_step b g _ _ _ _ _ (gop11 b g Ops)); [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [shiftCount].
  change (1 mod 64) with 1. cbn [Z.eqb Pos.eqb All].
  intro af. rewrite writeReg64. cbn [All].
  eapply (group_step b g _ _ _ _ _ (gop12 b g Ops)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply Next; [constructor; reflexivity|reflexivity|].
  change (add (W 2) (W (Z.shiftl (U (regs d R12)) 1)) = required (regs d R12)).
  rewrite add_comm, Z.shiftl_mul_pow2 by lia. reflexivity.
Qed.

Lemma gate_tier b g d i k Q :
  AtOp b g i (Mov64 (Reg RCX) (Imm 0)) ->
  AtOp b g (Datatypes.S i) (Bin And (Reg RCX) (Imm 1)) ->
  TotalImage b (dmem d) ->
  (forall t, Unchanged d t -> regs t R12 = regs d R12 ->
    regs t RAX = regs d RAX -> regs t RCX = W 0 ->
    totalRun b k Q (State t (groupPC b g (Datatypes.S (Datatypes.S i))))) ->
  totalRun b (2+k) Q (State d (groupPC b g i)).
Proof.
  intros Move AndOp Image Next.
  eapply (group_step b g _ _ d _ _ Move); [exact Image|].
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply (group_step b g _ _ _ _ _ AndOp); [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp All]. intro af.
  rewrite writeReg64. cbn [All].
  eapply Next; [constructor; reflexivity|reflexivity|reflexivity|reflexivity].
Qed.

Local Opaque totalRun presizeGate fits AguaL.len64.
Lemma gate_compare b g G m d x k Q :
  GroupOps b g -> TotalImage b (dmem d) -> MemRel G m (dmem d) ->
  PresizeSlot G (gArray g) (gLen g) (gBase g) ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> regs d R12 = x -> fits x = true ->
  (forall t, Unchanged d t -> regs t R12 = x ->
    totalRun b k Q (State t
      (if presizeGate m (gArray g) x then groupPC b g 18 else groupPC b g 37))) ->
  totalRun b (8+k) Q (State d (groupPC b g 10)).
Proof.
  intros Ops Image Mem Slot Table Value Fit Next.
  apply (gate_arithmetic b g d x (5+k)%nat Q Ops Image Value).
  intros r Kept Saved Computed.
  apply (gate_tier b g r 13 (3+k)%nat Q (gop13 b g Ops) (gop14 b g Ops)).
  { now rewrite (same_mem _ _ Kept). }
  intros s Frame Reg Size Zero.
  pose proof (unchanged_trans d r s Kept Frame) as Same.
  assert (Bytes : TotalImage b (dmem s)) by (now rewrite (same_mem _ _ Same)).
  assert (Heap : MemRel G m (dmem s)) by (now rewrite (same_mem _ _ Same)).
  assert (Ptr : U (regs s R15) = Z.of_nat (tableAddress G))
    by (now rewrite (same_table _ _ Same)).
  pose (len := AguaL.len64 m (AguaL.tier0 (gArray g))).
  eapply (group_step b g _ _ s _ _ (gop15 b g Ops)); [exact Bytes|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U len). split.
  { exact (presize_length G m s _ _ _ Heap Slot Ptr Zero). }
  rewrite W_U, writeReg64. cbn [All].
  pose (loaded := setReg s RCX len).
  eapply (group_step b g _ _ loaded _ _ (gop16 b g Ops)); [exact Bytes|].
  cbn [interp]. rewrite readReg64. cbn [readOp]. rewrite readReg64. cbn [All].
  pose (t := setFlags loaded (subFlags (regs s RAX) len (sub (regs s RAX) len))).
  assert (Keep : Unchanged s t) by (constructor; reflexivity).
  specialize (Next t (unchanged_trans d s t Same Keep) (eq_trans Reg Saved)).
  assert (Branch : test CA (status t) = negb (presizeGate m (gArray g) x)).
  { rewrite (gate_size _ _ _ Fit), <- Computed, <- Size.
    exact (above_fails_ule (regs s RAX) len). }
  eapply (group_step b g _ _ t _ _ (gop17 b g Ops)); [exact Bytes|].
  cbn [interp]. rewrite Branch, (gskip b g Ops).
  destruct (presizeGate m (gArray g) x); exact Next.
Qed.

Lemma gate_header b g G m d x k Q :
  GroupOps b g -> TotalImage b (dmem d) -> MemRel G m (dmem d) ->
  PresizeSlot G (gArray g) (gLen g) (gBase g) ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> regs d R12 = x ->
  presizeGate m (gArray g) x = true ->
  (forall t, Unchanged d t -> regs t R12 = x ->
    totalRun b k Q (State t
      (if presizeOK m (gArray g) x then groupPC b g 24 else groupPC b g 37))) ->
  totalRun b (6+k) Q (State d (groupPC b g 18)).
Proof.
  intros Ops Image Mem Slot Table Value Gate Next.
  apply (gate_tier b g d 18 (4+k)%nat Q (gop18 b g Ops) (gop19 b g Ops) Image).
  intros s Same Reg _ Zero.
  assert (Bytes : TotalImage b (dmem s)) by (now rewrite (same_mem _ _ Same)).
  assert (Heap : MemRel G m (dmem s)) by (now rewrite (same_mem _ _ Same)).
  assert (Ptr : U (regs s R15) = Z.of_nat (tableAddress G))
    by (now rewrite (same_table _ _ Same)).
  eapply (group_step b g _ _ s _ _ (gop20 b g Ops)); [exact Bytes|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (headerBase G (gArray g))). split.
  { exact (presize_base G m s _ _ _ Heap Slot Ptr Zero). }
  rewrite W_U, writeReg64. cbn [All].
  pose (base := setReg s RAX (headerBase G (gArray g))).
  pose (v := AguaL.getD (W 0) (AguaL.words m (AguaL.tier0 (gArray g))) 0).
  eapply (group_step b g _ _ base _ _ (gop21 b g Ops)); [exact Bytes|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U v). split.
  { exact (presize_read_header G m base _ _ _ x Heap Slot Gate eq_refl). }
  rewrite W_U, writeReg64. cbn [All].
  pose (loaded := setReg base RAX v).
  eapply (group_step b g _ _ loaded _ _ (gop22 b g Ops)); [exact Bytes|].
  cbn [interp]. rewrite readReg64. cbn [readOp All].
  pose (t := setFlags loaded (subFlags v (W 0) (sub v (W 0)))).
  assert (Keep : Unchanged s t) by (constructor; reflexivity).
  specialize (Next t (unchanged_trans d s t Same Keep) (eq_trans Reg Value)).
  assert (Branch : test CNE (status t) = negb (presizeOK m (gArray g) x)).
  { unfold presizeOK. rewrite Gate. exact (cmp_not_equal v (W 0)). }
  eapply (group_step b g _ _ t _ _ (gop23 b g Ops)); [exact Bytes|].
  cbn [interp]. rewrite Branch, (gskip b g Ops).
  destruct (presizeOK m (gArray g) x); exact Next.
Qed.

Theorem gate_run b g G m d x k Q :
  GroupOps b g -> TotalImage b (dmem d) -> MemRel G m (dmem d) ->
  PresizeSlot G (gArray g) (gLen g) (gBase g) ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> regs d R12 = x -> fits x = true ->
  (forall t, Unchanged d t -> regs t R12 = x ->
    totalRun b k Q (State t
      (if presizeOK m (gArray g) x then groupPC b g 24 else groupPC b g 37))) ->
  totalRun b (gateCost m (gArray g) x + k) Q (State d (groupPC b g 10)).
Proof.
  intros Ops Image Mem Slot Table Value Fit Next.
  unfold gateCost. destruct (presizeGate m (gArray g) x) eqn:Gate.
  - apply (gate_compare b g G m d x (6+k)%nat Q Ops Image Mem Slot Table Value Fit).
    intros t Keep Reg. rewrite Gate.
    apply (gate_header b g G m t x k Q Ops).
    + now rewrite (same_mem _ _ Keep).
    + now rewrite (same_mem _ _ Keep).
    + exact Slot.
    + now rewrite (same_table _ _ Keep).
    + exact Reg.
    + exact Gate.
    + intros u Frame R. exact (Next u (unchanged_trans d t u Keep Frame) R).
  - apply (gate_compare b g G m d x k Q Ops Image Mem Slot Table Value Fit).
    intros t Keep Reg. rewrite Gate.
    specialize (Next t Keep Reg). unfold presizeOK in Next.
    rewrite Gate in Next. exact Next.
Qed.

End X64PresizeGate.
Print Assumptions X64PresizeGate.gate_run.
