(** The alignment, lower and upper bounds, array-length and header
    tests in both semantics. Failure to meet any condition skips the
    update at the same target. The cost is determined by the tested data. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64CompilerBin
  X64PresizeBodyBytes X64PresizeGroups X64PresizeReads X64PresizeLimits
  X64PresizeGate X64PresizeNumericBytes X64PresizeNumericGroups
  AguaL AguaLConsPresize AguaLPhysicalLayout AguaLPhysicalMemory.
Import X64Words X64 X64Proofs X64CompilerBin X64PresizeBodyBytes
  X64PresizeGroups X64PresizeReads X64PresizeLimits X64PresizeGate
  X64PresizeNumericBytes X64PresizeNumericGroups AguaLConsPresize
  AguaLPhysicalLayout AguaLPhysicalMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64PresizeNumericGate.

Lemma paired_mask_run b g d x k Q :
  PairedGroup b g -> TotalImage b (dmem d) -> regs d RBX = x ->
  (forall t, Unchanged d t -> regs t R12 = x ->
    TotalPath b k Q (State t
      (if AguaL.evalCmp AguaL.Eq (evalBin BAnd x (W 7)) (W 0)
       then groupPC b g 5 else groupPC b g 37))) ->
  TotalPath b (5+k) Q (State d (groupPC b g 0)).
Proof.
  intros Ops Image Value Next. subst x.
  eapply (paired_group_step b g _ _ d _ _ (jop0 b g Ops)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (paired_group_step b g _ _ _ _ _ (jop1 b g Ops)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (paired_group_step b g _ _ _ _ _ (jop2 b g Ops)); [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp All]. intro flag.
  rewrite writeReg64. cbn [All].
  pose (v := evalBin BAnd (regs d RBX) (W 7)).
  pose (copied := setReg (setReg d R12 (regs d RBX)) RAX (regs d RBX)).
  pose (masked := setReg (setFlags copied (fromResult v false flag false)) RAX v).
  eapply (paired_group_step b g _ _ masked _ _ (jop3 b g Ops)); [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp All].
  pose (t := setFlags masked (subFlags v (W 0) (sub v (W 0)))).
  assert (Keep : Unchanged d t) by (constructor; reflexivity).
  specialize (Next t Keep eq_refl).
  eapply (paired_group_step b g _ _ t _ _ (jop4 b g Ops)); [exact Image|].
  assert (Branch : test CNE (status t) = negb (AguaL.evalCmp AguaL.Eq v (W 0)))
    by exact (cmp_not_equal v (W 0)).
  cbn [interp]. rewrite Branch, (paired_gskip b g Ops). fold v in Next.
  revert Next. destruct (AguaL.evalCmp AguaL.Eq v (W 0)); intro Next; exact Next.
Qed.

Lemma paired_lower_run b g d x k Q :
  PairedGroup b g -> TotalImage b (dmem d) -> regs d R12 = x ->
  (forall t, Unchanged d t -> regs t R12 = x ->
    TotalPath b k Q (State t
      (if AguaL.evalCmp AguaL.Ule (W 8) x then groupPC b g 7 else groupPC b g 37))) ->
  TotalPath b (2+k) Q (State d (groupPC b g 5)).
Proof.
  intros Ops Image Value Next. subst x.
  eapply (paired_group_step b g _ _ d _ _ (jop5 b g Ops)); [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp All].
  pose (t := setFlags d (subFlags (regs d R12) (W 8) (sub (regs d R12) (W 8)))).
  assert (Keep : Unchanged d t) by (constructor; reflexivity).
  specialize (Next t Keep eq_refl).
  eapply (paired_group_step b g _ _ t _ _ (jop6 b g Ops)); [exact Image|].
  assert (Branch : test CB (status t) = negb (AguaL.evalCmp AguaL.Ule (W 8) (regs d R12)))
    by exact (below_fails_ule (regs d R12) (W 8)).
  cbn [interp]. rewrite Branch, (paired_gskip b g Ops).
  revert Next. destruct (AguaL.evalCmp AguaL.Ule (W 8) (regs d R12)); intro Next; exact Next.
Qed.

Lemma paired_upper_run b g d x k Q :
  PairedGroup b g -> TotalImage b (dmem d) -> regs d R12 = x ->
  (forall t, Unchanged d t -> regs t R12 = x ->
    TotalPath b k Q (State t
      (if AguaL.evalCmp AguaL.Ule x (W 1152921504606846976)
       then groupPC b g 10 else groupPC b g 37))) ->
  TotalPath b (3+k) Q (State d (groupPC b g 7)).
Proof.
  intros Ops Image Value Next. subst x.
  eapply (paired_group_step b g _ _ d _ _ (jop7 b g Ops)); [exact Image|].
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply (paired_group_step b g _ _ _ _ _ (jop8 b g Ops)); [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp]. rewrite readReg64. cbn [All].
  pose (hi := W 1152921504606846976).
  pose (t := setFlags (setReg d RAX hi) (subFlags hi (regs d R12) (sub hi (regs d R12)))).
  assert (Keep : Unchanged d t) by (constructor; reflexivity).
  specialize (Next t Keep eq_refl).
  eapply (paired_group_step b g _ _ t _ _ (jop9 b g Ops)); [exact Image|].
  assert (Branch : test CB (status t) = negb (AguaL.evalCmp AguaL.Ule (regs d R12) hi))
    by exact (below_fails_ule hi (regs d R12)).
  cbn [interp]. rewrite Branch, (paired_gskip b g Ops). fold hi in Next.
  revert Next. destruct (AguaL.evalCmp AguaL.Ule (regs d R12) hi); intro Next; exact Next.
Qed.

Local Opaque TotalPath AguaL.evalCmp evalBin W U.
Theorem paired_limit_run b g d x k Q :
  PairedGroup b g -> TotalImage b (dmem d) -> regs d RBX = x ->
  (forall t, Unchanged d t -> regs t R12 = x ->
    TotalPath b k Q (State t (if fits x then groupPC b g 10 else groupPC b g 37))) ->
  TotalPath b (limitCost x + k) Q (State d (groupPC b g 0)).
Proof.
  intros Ops Image Value Next. unfold fits in Next. unfold limitCost.
  pose (more := if AguaL.evalCmp AguaL.Ule (W 8) x then 5%nat else 2%nat).
  pose (rest := if AguaL.evalCmp AguaL.Eq (evalBin BAnd x (W 7)) (W 0) then more else 0%nat).
  replace (if AguaL.evalCmp AguaL.Eq (evalBin BAnd x (W 7)) (W 0)
           then if AguaL.evalCmp AguaL.Ule (W 8) x then 10%nat else 7%nat else 5%nat)
    with (5 + rest)%nat by (unfold rest, more;
      destruct (AguaL.evalCmp AguaL.Eq (evalBin BAnd x (W 7)) (W 0)),
        (AguaL.evalCmp AguaL.Ule (W 8) x); reflexivity).
  rewrite <- Nat.add_assoc.
  apply (paired_mask_run b g d x (rest+k)%nat Q Ops Image Value).
  intros t Keep R. unfold rest.
  revert Next. destruct (AguaL.evalCmp AguaL.Eq (evalBin BAnd x (W 7)) (W 0));
    intro Next; [|exact (Next t Keep R)].
  assert (Bytes : TotalImage b (dmem t)) by (now rewrite (same_mem _ _ Keep)).
  unfold more. replace (if AguaL.evalCmp AguaL.Ule (W 8) x then 5%nat else 2%nat)
    with (2 + (if AguaL.evalCmp AguaL.Ule (W 8) x then 3 else 0))%nat
    by (destruct (AguaL.evalCmp AguaL.Ule (W 8) x); reflexivity).
  rewrite <- Nat.add_assoc.
  apply (paired_lower_run b g t x ((if AguaL.evalCmp AguaL.Ule (W 8) x then 3 else 0)+k)%nat
    Q Ops Bytes R).
  intros u Frame Reg. pose proof (unchanged_trans d t u Keep Frame) as Same.
  revert Next. destruct (AguaL.evalCmp AguaL.Ule (W 8) x); intro Next; [|exact (Next u Same Reg)].
  apply (paired_upper_run b g u x k Q Ops); [now rewrite (same_mem _ _ Same)|exact Reg|].
  intros h Stable H. exact (Next h (unchanged_trans d u h Same Stable) H).
Qed.

Local Transparent AguaL.evalCmp evalBin W U.

Lemma paired_gate_arithmetic b g d x k Q :
  PairedGroup b g -> TotalImage b (dmem d) -> regs d R12 = x ->
  (forall t, Unchanged d t -> regs t R12 = x -> regs t RAX = required x ->
    TotalPath b k Q (State t (groupPC b g 13))) ->
  TotalPath b (3+k) Q (State d (groupPC b g 10)).
Proof.
  intros Ops Image Value Next. subst x.
  eapply (paired_group_step b g _ _ d _ _ (jop10 b g Ops)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (paired_group_step b g _ _ _ _ _ (jop11 b g Ops)); [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [shiftCount].
  change (1 mod 64) with 1. cbn [Z.eqb Pos.eqb All].
  intro af. rewrite writeReg64. cbn [All].
  eapply (paired_group_step b g _ _ _ _ _ (jop12 b g Ops)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply Next; [constructor; reflexivity|reflexivity|].
  change (add (W 2) (W (Z.shiftl (U (regs d R12)) 1)) = required (regs d R12)).
  rewrite add_comm, Z.shiftl_mul_pow2 by lia. reflexivity.
Qed.

Lemma paired_gate_tier b g d i k Q :
  PairedAt b g i (Mov64 (Reg RCX) (Imm 0)) ->
  PairedAt b g (Datatypes.S i) (Bin And (Reg RCX) (Imm 1)) ->
  TotalImage b (dmem d) ->
  (forall t, Unchanged d t -> regs t R12 = regs d R12 ->
    regs t RAX = regs d RAX -> regs t RCX = W 0 ->
    TotalPath b k Q (State t (groupPC b g (Datatypes.S (Datatypes.S i))))) ->
  TotalPath b (2+k) Q (State d (groupPC b g i)).
Proof.
  intros Move AndOp Image Next.
  eapply (paired_group_step b g _ _ d _ _ Move); [exact Image|].
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply (paired_group_step b g _ _ _ _ _ AndOp); [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp All]. intro af.
  rewrite writeReg64. cbn [All].
  eapply Next; [constructor; reflexivity|reflexivity|reflexivity|reflexivity].
Qed.

Local Opaque TotalPath presizeGate fits AguaL.len64.
Lemma paired_gate_compare b g G m d x k Q :
  PairedGroup b g -> TotalImage b (dmem d) -> MemRel G m (dmem d) ->
  PresizeSlot G (gArray g) (gLen g) (gBase g) ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> regs d R12 = x -> fits x = true ->
  (forall t, Unchanged d t -> regs t R12 = x ->
    TotalPath b k Q (State t
      (if presizeGate m (gArray g) x then groupPC b g 18 else groupPC b g 37))) ->
  TotalPath b (8+k) Q (State d (groupPC b g 10)).
Proof.
  intros Ops Image Mem Slot Table Value Fit Next.
  apply (paired_gate_arithmetic b g d x (5+k)%nat Q Ops Image Value).
  intros r Kept Saved Computed.
  apply (paired_gate_tier b g r 13 (3+k)%nat Q (jop13 b g Ops) (jop14 b g Ops)).
  { now rewrite (same_mem _ _ Kept). }
  intros s Frame Reg Size Zero.
  pose proof (unchanged_trans d r s Kept Frame) as Same.
  assert (Bytes : TotalImage b (dmem s)) by (now rewrite (same_mem _ _ Same)).
  assert (Heap : MemRel G m (dmem s)) by (now rewrite (same_mem _ _ Same)).
  assert (Ptr : U (regs s R15) = Z.of_nat (tableAddress G))
    by (now rewrite (same_table _ _ Same)).
  pose (len := AguaL.len64 m (AguaL.tier0 (gArray g))).
  eapply (paired_group_step b g _ _ s _ _ (jop15 b g Ops)); [exact Bytes|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U len). split.
  { exact (presize_length G m s _ _ _ Heap Slot Ptr Zero). }
  rewrite W_U, writeReg64. cbn [All].
  pose (loaded := setReg s RCX len).
  eapply (paired_group_step b g _ _ loaded _ _ (jop16 b g Ops)); [exact Bytes|].
  cbn [interp]. rewrite readReg64. cbn [readOp]. rewrite readReg64. cbn [All].
  pose (t := setFlags loaded (subFlags (regs s RAX) len (sub (regs s RAX) len))).
  assert (Keep : Unchanged s t) by (constructor; reflexivity).
  specialize (Next t (unchanged_trans d s t Same Keep) (eq_trans Reg Saved)).
  assert (Branch : test CA (status t) = negb (presizeGate m (gArray g) x)).
  { rewrite (gate_size _ _ _ Fit), <- Computed, <- Size.
    exact (above_fails_ule (regs s RAX) len). }
  eapply (paired_group_step b g _ _ t _ _ (jop17 b g Ops)); [exact Bytes|].
  cbn [interp]. rewrite Branch, (paired_gskip b g Ops).
  destruct (presizeGate m (gArray g) x); exact Next.
Qed.

Lemma paired_gate_header b g G m d x k Q :
  PairedGroup b g -> TotalImage b (dmem d) -> MemRel G m (dmem d) ->
  PresizeSlot G (gArray g) (gLen g) (gBase g) ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> regs d R12 = x ->
  presizeGate m (gArray g) x = true ->
  (forall t, Unchanged d t -> regs t R12 = x ->
    TotalPath b k Q (State t
      (if presizeOK m (gArray g) x then groupPC b g 24 else groupPC b g 37))) ->
  TotalPath b (6+k) Q (State d (groupPC b g 18)).
Proof.
  intros Ops Image Mem Slot Table Value Gate Next.
  apply (paired_gate_tier b g d 18 (4+k)%nat Q (jop18 b g Ops) (jop19 b g Ops) Image).
  intros s Same Reg _ Zero.
  assert (Bytes : TotalImage b (dmem s)) by (now rewrite (same_mem _ _ Same)).
  assert (Heap : MemRel G m (dmem s)) by (now rewrite (same_mem _ _ Same)).
  assert (Ptr : U (regs s R15) = Z.of_nat (tableAddress G))
    by (now rewrite (same_table _ _ Same)).
  eapply (paired_group_step b g _ _ s _ _ (jop20 b g Ops)); [exact Bytes|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U (headerBase G (gArray g))). split.
  { exact (presize_base G m s _ _ _ Heap Slot Ptr Zero). }
  rewrite W_U, writeReg64. cbn [All].
  pose (base := setReg s RAX (headerBase G (gArray g))).
  pose (v := AguaL.getD (W 0) (AguaL.words m (AguaL.tier0 (gArray g))) 0).
  eapply (paired_group_step b g _ _ base _ _ (jop21 b g Ops)); [exact Bytes|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U v). split.
  { exact (presize_read_header G m base _ _ _ x Heap Slot Gate eq_refl). }
  rewrite W_U, writeReg64. cbn [All].
  pose (loaded := setReg base RAX v).
  eapply (paired_group_step b g _ _ loaded _ _ (jop22 b g Ops)); [exact Bytes|].
  cbn [interp]. rewrite readReg64. cbn [readOp All].
  pose (t := setFlags loaded (subFlags v (W 0) (sub v (W 0)))).
  assert (Keep : Unchanged s t) by (constructor; reflexivity).
  specialize (Next t (unchanged_trans d s t Same Keep) (eq_trans Reg Value)).
  assert (Branch : test CNE (status t) = negb (presizeOK m (gArray g) x)).
  { unfold presizeOK. rewrite Gate. exact (cmp_not_equal v (W 0)). }
  eapply (paired_group_step b g _ _ t _ _ (jop23 b g Ops)); [exact Bytes|].
  cbn [interp]. rewrite Branch, (paired_gskip b g Ops).
  destruct (presizeOK m (gArray g) x); exact Next.
Qed.

Theorem paired_gate_run b g G m d x k Q :
  PairedGroup b g -> TotalImage b (dmem d) -> MemRel G m (dmem d) ->
  PresizeSlot G (gArray g) (gLen g) (gBase g) ->
  U (regs d R15) = Z.of_nat (tableAddress G) -> regs d R12 = x -> fits x = true ->
  (forall t, Unchanged d t -> regs t R12 = x ->
    TotalPath b k Q (State t
      (if presizeOK m (gArray g) x then groupPC b g 24 else groupPC b g 37))) ->
  TotalPath b (gateCost m (gArray g) x + k) Q (State d (groupPC b g 10)).
Proof.
  intros Ops Image Mem Slot Table Value Fit Next.
  unfold gateCost. destruct (presizeGate m (gArray g) x) eqn:Gate.
  - apply (paired_gate_compare b g G m d x (6+k)%nat Q Ops Image Mem Slot Table Value Fit).
    intros t Keep Reg. rewrite Gate.
    apply (paired_gate_header b g G m t x k Q Ops).
    + now rewrite (same_mem _ _ Keep).
    + now rewrite (same_mem _ _ Keep).
    + exact Slot.
    + now rewrite (same_table _ _ Keep).
    + exact Reg.
    + exact Gate.
    + intros u Frame R. exact (Next u (unchanged_trans d t u Keep Frame) R).
  - apply (paired_gate_compare b g G m d x k Q Ops Image Mem Slot Table Value Fit).
    intros t Keep Reg. rewrite Gate.
    specialize (Next t Keep Reg). unfold presizeOK in Next.
    rewrite Gate in Next. exact Next.
Qed.

End X64PresizeNumericGate.
