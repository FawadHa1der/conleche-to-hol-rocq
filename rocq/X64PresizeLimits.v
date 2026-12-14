(** Initial alignment and unsigned bounds tests of each presize group.
    Every jump to the skip label reaches the same RSI clear. The first
    CMP overwrites the flags of AND for both possible values of AF. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words X64 X64Proofs X64CompilerBin AguaL
  X64PresizeBodyBytes X64PresizeGroups.
Import X64Words X64 X64Proofs X64CompilerBin X64PresizeBodyBytes X64PresizeGroups.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64PresizeLimits.

Definition fits x :=
  AguaL.evalCmp AguaL.Eq (evalBin BAnd x (W 7)) (W 0) &&
  (AguaL.evalCmp AguaL.Ule (W 8) x &&
   AguaL.evalCmp AguaL.Ule x (W 1152921504606846976)).

Definition limitCost x :=
  if AguaL.evalCmp AguaL.Eq (evalBin BAnd x (W 7)) (W 0) then
    if AguaL.evalCmp AguaL.Ule (W 8) x then 10%nat else 7%nat
  else 5%nat.

Lemma below_fails_ule a b :
  test CB (subFlags a b (sub a b)) = negb (AguaL.evalCmp AguaL.Ule b a).
Proof.
  rewrite cmp_unsigned_below. cbn [AguaL.evalCmp].
  destruct (U b <=? U a) eqn:Bound.
  - apply Z.leb_le in Bound. apply Z.ltb_ge. exact Bound.
  - apply Z.leb_gt in Bound. apply Z.ltb_lt. exact Bound.
Qed.

Lemma mask_run b g d x k Q :
  GroupOps b g -> TotalImage b (dmem d) -> regs d RBX = x ->
  (forall t, Unchanged d t -> regs t R12 = x ->
    totalRun b k Q (State t
      (if AguaL.evalCmp AguaL.Eq (evalBin BAnd x (W 7)) (W 0)
       then groupPC b g 5 else groupPC b g 37))) ->
  totalRun b (5+k) Q (State d (groupPC b g 0)).
Proof.
  intros Ops Image Value Next. subst x.
  eapply (group_step b g _ _ d _ _ (gop0 b g Ops)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (group_step b g _ _ _ _ _ (gop1 b g Ops)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (group_step b g _ _ _ _ _ (gop2 b g Ops)); [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp All]. intro flag.
  rewrite writeReg64. cbn [All].
  pose (v := evalBin BAnd (regs d RBX) (W 7)).
  pose (copied := setReg (setReg d R12 (regs d RBX)) RAX (regs d RBX)).
  pose (masked := setReg (setFlags copied (fromResult v false flag false)) RAX v).
  eapply (group_step b g _ _ masked _ _ (gop3 b g Ops)); [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp All].
  pose (t := setFlags masked (subFlags v (W 0) (sub v (W 0)))).
  assert (Keep : Unchanged d t) by (constructor; reflexivity).
  specialize (Next t Keep eq_refl).
  eapply (group_step b g _ _ t _ _ (gop4 b g Ops)); [exact Image|].
  assert (Branch : test CNE (status t) = negb (AguaL.evalCmp AguaL.Eq v (W 0)))
    by exact (cmp_not_equal v (W 0)).
  cbn [interp]. rewrite Branch, (gskip b g Ops). fold v in Next.
  revert Next. destruct (AguaL.evalCmp AguaL.Eq v (W 0)); intro Next; exact Next.
Qed.

Lemma lower_run b g d x k Q :
  GroupOps b g -> TotalImage b (dmem d) -> regs d R12 = x ->
  (forall t, Unchanged d t -> regs t R12 = x ->
    totalRun b k Q (State t
      (if AguaL.evalCmp AguaL.Ule (W 8) x then groupPC b g 7 else groupPC b g 37))) ->
  totalRun b (2+k) Q (State d (groupPC b g 5)).
Proof.
  intros Ops Image Value Next. subst x.
  eapply (group_step b g _ _ d _ _ (gop5 b g Ops)); [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp All].
  pose (t := setFlags d (subFlags (regs d R12) (W 8) (sub (regs d R12) (W 8)))).
  assert (Keep : Unchanged d t) by (constructor; reflexivity).
  specialize (Next t Keep eq_refl).
  eapply (group_step b g _ _ t _ _ (gop6 b g Ops)); [exact Image|].
  assert (Branch : test CB (status t) = negb (AguaL.evalCmp AguaL.Ule (W 8) (regs d R12)))
    by exact (below_fails_ule (regs d R12) (W 8)).
  cbn [interp]. rewrite Branch, (gskip b g Ops).
  revert Next. destruct (AguaL.evalCmp AguaL.Ule (W 8) (regs d R12)); intro Next; exact Next.
Qed.

Lemma upper_run b g d x k Q :
  GroupOps b g -> TotalImage b (dmem d) -> regs d R12 = x ->
  (forall t, Unchanged d t -> regs t R12 = x ->
    totalRun b k Q (State t
      (if AguaL.evalCmp AguaL.Ule x (W 1152921504606846976)
       then groupPC b g 10 else groupPC b g 37))) ->
  totalRun b (3+k) Q (State d (groupPC b g 7)).
Proof.
  intros Ops Image Value Next. subst x.
  eapply (group_step b g _ _ d _ _ (gop7 b g Ops)); [exact Image|].
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply (group_step b g _ _ _ _ _ (gop8 b g Ops)); [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [readOp]. rewrite readReg64. cbn [All].
  pose (hi := W 1152921504606846976).
  pose (t := setFlags (setReg d RAX hi) (subFlags hi (regs d R12) (sub hi (regs d R12)))).
  assert (Keep : Unchanged d t) by (constructor; reflexivity).
  specialize (Next t Keep eq_refl).
  eapply (group_step b g _ _ t _ _ (gop9 b g Ops)); [exact Image|].
  assert (Branch : test CB (status t) = negb (AguaL.evalCmp AguaL.Ule (regs d R12) hi))
    by exact (below_fails_ule hi (regs d R12)).
  cbn [interp]. rewrite Branch, (gskip b g Ops). fold hi in Next.
  revert Next. destruct (AguaL.evalCmp AguaL.Ule (regs d R12) hi); intro Next; exact Next.
Qed.

Local Opaque totalRun AguaL.evalCmp evalBin W U.
Theorem limit_run b g d x k Q :
  GroupOps b g -> TotalImage b (dmem d) -> regs d RBX = x ->
  (forall t, Unchanged d t -> regs t R12 = x ->
    totalRun b k Q (State t (if fits x then groupPC b g 10 else groupPC b g 37))) ->
  totalRun b (limitCost x + k) Q (State d (groupPC b g 0)).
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
  apply (mask_run b g d x (rest+k)%nat Q Ops Image Value).
  intros t Keep R. unfold rest.
  revert Next. destruct (AguaL.evalCmp AguaL.Eq (evalBin BAnd x (W 7)) (W 0));
    intro Next; [|exact (Next t Keep R)].
  assert (Bytes : TotalImage b (dmem t)) by (now rewrite (same_mem _ _ Keep)).
  unfold more. replace (if AguaL.evalCmp AguaL.Ule (W 8) x then 5%nat else 2%nat)
    with (2 + (if AguaL.evalCmp AguaL.Ule (W 8) x then 3 else 0))%nat
    by (destruct (AguaL.evalCmp AguaL.Ule (W 8) x); reflexivity).
  rewrite <- Nat.add_assoc.
  apply (lower_run b g t x ((if AguaL.evalCmp AguaL.Ule (W 8) x then 3 else 0)+k)%nat
    Q Ops Bytes R).
  intros u Frame Reg. pose proof (unchanged_trans d t u Keep Frame) as Same.
  revert Next. destruct (AguaL.evalCmp AguaL.Ule (W 8) x); intro Next; [|exact (Next u Same Reg)].
  apply (upper_run b g u x k Q Ops); [now rewrite (same_mem _ _ Same)|exact Reg|].
  intros h Stable H. exact (Next h (unchanged_trans d u h Same Stable) H).
Qed.
End X64PresizeLimits.
Print Assumptions X64PresizeLimits.limit_run.
