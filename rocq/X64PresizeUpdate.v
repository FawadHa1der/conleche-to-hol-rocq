(** Compose the variable-length guards and store. Failed tests skip
    directly to the same final MOV as a completed header write. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64CompilerBin X64PresizeBodyBytes
  X64PresizeGroups X64PresizeLimits X64PresizeReads X64PresizeGate
  X64PresizeState X64PresizeWrite AguaL AguaLConsPresize AguaLPhysicalLayout.
Import X64Words X64 X64CompilerBin X64PresizeBodyBytes X64PresizeGroups
  X64PresizeLimits X64PresizeReads X64PresizeGate X64PresizeState
  X64PresizeWrite AguaLConsPresize AguaLPhysicalLayout.
Open Scope nat_scope.
Unset Implicit Arguments.
Module X64PresizeUpdate.
Local Opaque totalRun U W evalBin AguaL.len64.

Definition writeCost m a x := if presizeOK m a x then 13 else 0.
Definition restCost m a x := if fits x then gateCost m a x + writeCost m a x else 0.
Definition updateSteps m a x := limitCost x + (restCost m a x + 1).

Lemma update_bounds m a x : 6 <= updateSteps m a x <= 38.
Proof.
  unfold updateSteps.
  assert (Limit : 5 <= limitCost x <= 10).
  { unfold limitCost. destruct (AguaL.evalCmp AguaL.Eq
      (evalBin BAnd x (W 7)) (W 0)), (AguaL.evalCmp AguaL.Ule (W 8) x); lia. }
  assert (Rest : restCost m a x <= 27).
  { unfold restCost. destruct (fits x); [|lia].
    unfold gateCost, writeCost.
    destruct (presizeGate m a x), (presizeOK m a x); lia. }
  lia.
Qed.

Lemma skip_amount m a x : fits x = false -> presizeMem m a x = m.
Proof.
  intro Skip. unfold presizeMem. destruct (presizeOK m a x) eqn:OK; [|reflexivity].
  unfold presizeOK, presizeGate in OK. rewrite !andb_true_iff in OK.
  assert (Fit : fits x = true) by (unfold fits; rewrite !andb_true_iff; tauto).
  congruence.
Qed.

Theorem update_run b g G m origin d x n Q :
  GroupOps b g -> LayoutOk G -> Apart b G -> Ready b G m origin d ->
  PresizeSlot G (gArray g) (gLen g) (gBase g) -> regs d RBX = x ->
  (forall t, Ready b G (presizeMem m (gArray g) x) origin t ->
    totalRun b n Q (State t (groupPC b g 38))) ->
  totalRun b (updateSteps m (gArray g) x + n) Q (State d (groupPC b g 0)).
Proof.
  intros Ops Layout Safe Start Slot Val Next.
  assert (Last : forall t, Ready b G (presizeMem m (gArray g) x) origin t ->
      totalRun b (1+n) Q (State t (groupPC b g 37))).
  { intros t ReadyT.
    eapply (group_step b g n Q t _ _ (gop37 _ _ Ops));
      [exact (pr_image _ _ _ _ _ ReadyT)|].
    cbn [interp readOp]. rewrite writeReg64. cbn [All].
    apply Next. eapply ready_unchanged; [exact ReadyT|constructor; reflexivity]. }
  unfold updateSteps. rewrite <- !Nat.add_assoc.
  apply (limit_run b g d x _ Q Ops (pr_image _ _ _ _ _ Start) Val).
  intros t Keep R.
  pose proof (ready_unchanged b G m origin d t Start Keep) as T.
  unfold restCost. destruct (fits x) eqn:Fit.
  - rewrite <- Nat.add_assoc.
    apply (gate_run b g G m t x _ Q Ops (pr_image _ _ _ _ _ T)
      (pr_mem _ _ _ _ _ T) Slot (pr_r15 _ _ _ _ _ T) R Fit).
    intros u Frame Value.
    pose proof (ready_unchanged b G m origin t u T Frame) as E.
    unfold writeCost. destruct (presizeOK m (gArray g) x) eqn:OK.
    + exact (write_run b g G m origin u x (1+n) Q Ops Layout Safe E Slot OK Value Last).
    + apply Last. unfold presizeMem. now rewrite OK.
  - apply Last. now rewrite (skip_amount m (gArray g) x Fit).
Qed.

End X64PresizeUpdate.
Print Assumptions X64PresizeUpdate.update_run.
