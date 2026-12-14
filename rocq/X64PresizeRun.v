(** From the matched-pin call to RET. There is one SUB, then three
    22-instruction rounding blocks with variable-length guards and
    updates, and finally four epilogue instructions. The input length
    is read anew from the physical table in each block. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64CheckAPinBytes X64PinLoopExit
  X64PresizeBytes X64PresizeBodyBytes X64PresizeOps X64PresizeFrame
  X64PresizeGroups X64PresizeReads X64PresizeState X64PresizeReturn
  X64PresizeRound X64PresizeUpdate AguaL AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLConsPresize AguaLPresizeTables AguaLCheckLoadedCapacity
  AguaLCheckLoadedPresize AguaCheckerTable.
Import X64Words X64 X64CheckAPinBytes X64PinLoopExit X64PresizeBytes
  X64PresizeBodyBytes X64PresizeOps X64PresizeFrame X64PresizeGroups
  X64PresizeReads X64PresizeState X64PresizeReturn X64PresizeRound
  X64PresizeUpdate AguaLPhysicalLayout AguaLPhysicalMemory AguaLConsPresize
  AguaLPresizeTables AguaLCheckLoadedCapacity AguaLCheckLoadedPresize.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64PresizeRun.
Local Opaque totalRun presizeAmount presizeMem loaded checkerTable updateSteps.

Definition partSteps m a shift :=
  (22 + updateSteps m a (presizeAmount m 243 shift))%nat.
Definition partMem m a shift := presizeMem m a (presizeAmount m 243 shift).

Lemma part_run b g G m origin d start shift n Q :
  Round b g start shift -> GroupOps b g ->
  LayoutOk G -> layoutTable G = checkerTable -> Apart b G ->
  PresizeSlot G (gArray g) (gLen g) (gBase g) -> Ready b G m origin d ->
  (forall t, Ready b G (partMem m (gArray g) shift) origin t ->
    totalRun b n Q (State t (groupPC b g 38))) ->
  totalRun b (partSteps m (gArray g) shift + n) Q (State d (presizeOffset b start)).
Proof.
  intros R Ops Layout Table Safe Slot Start Next.
  unfold partSteps. rewrite <- Nat.add_assoc.
  apply (round_run b g G m origin d start shift _ Q R Table Start).
  intros t Keep Value.
  exact (update_run b g G m origin t (presizeAmount m 243 shift) n Q
    Ops Layout Safe Keep Slot Value Next).
Qed.

Definition bodySteps m :=
  let first := partMem m 5 6 in
  let second := partMem first 28 9 in
  (partSteps m 5 6 + (partSteps first 28 9 + (partSteps second 30 10 + 4)))%nat.

Lemma parts_mem m :
  partMem (partMem (partMem m 5 6) 28 9) 30 10 = presizeTablesMem m 243 5 28 30.
Proof.
  unfold partMem, presizeTablesMem. now rewrite !presize_amount_mem.
Qed.

Record PresizeResult b G m origin s : Prop := {
  result_memory : MemRel G (presizeTablesMem m 243 5 28 30) (dmem (machine s));
  result_frame : forall q, OutsideStores G origin q -> dmem (machine s) q = dmem origin q;
  result_pc : pc s = afterPresizeCall b;
  result_zero : regs (machine s) RAX = W 0;
  result_sp : regs (machine s) RSP = add (regs origin RSP) (W 8);
  result_table : U (regs (machine s) R15) = Z.of_nat (tableAddress G);
  result_fuel : regs (machine s) R14 = regs origin R14;
  result_vec : zmms (machine s) = zmms origin;
  result_code : TotalImage b (dmem (machine s))
}.

Theorem presize_body_steps b G m origin d :
  LayoutOk G -> layoutTable G = checkerTable -> Apart b G ->
  Ready b G m origin d ->
  totalRun b (bodySteps m) (PresizeResult b G m origin) (State d (presizeOffset b 4)).
Proof.
  intros Layout Table Safe Start.
  pose (Q := PresizeResult b G m origin).
  pose (m1 := partMem m 5 6). pose (m2 := partMem m1 28 9).
  apply (part_run b appGroup G m origin d 4 6
    (partSteps m1 28 9 + (partSteps m2 30 10 + 4))%nat Q (app_round b)
    (app_group b) Layout Table Safe (app_slot G Table) Start).
  intros t T.
  apply (part_run b lamGroup G m1 origin t 257 9 (partSteps m2 30 10 + 4)%nat Q
    (lam_round b) (lam_group b) Layout Table Safe (lam_slot G Table) T).
  intros u E.
  apply (part_run b allGroup G m2 origin u 520 10 4 Q (all_round b)
    (all_group b) Layout Table Safe (forall_slot G Table) E).
  intros v V.
  change (Ready b G (partMem (partMem (partMem m 5 6) 28 9) 30 10) origin v) in V.
  rewrite parts_mem in V.
  destruct V as [Mem Bounds SP Ret TableV Fuel Vec Code Frame].
  apply (presize_return_steps b origin v Q Code SP Ret).
  pose proof (presize_return_fields b origin v SP) as Exit.
  constructor; [exact Mem|exact Frame|reflexivity|reflexivity|
    exact (presize_return_stack _ _ _ _ Exit)|exact TableV|exact Fuel|exact Vec|exact Code].
Qed.

Definition presizeSteps input pins := (1 + bodySteps (loaded input pins))%nat.

Theorem presize_steps_bounds input pins :
  (89 <= presizeSteps input pins <= 185)%nat.
Proof.
  unfold presizeSteps, bodySteps, partSteps. cbn zeta.
  pose (m := loaded input pins).
  pose (m1 := partMem m 5 6). pose (m2 := partMem m1 28 9).
  pose proof (update_bounds m 5 (presizeAmount m 243 6)).
  pose proof (update_bounds m1 28 (presizeAmount m1 243 9)).
  pose proof (update_bounds m2 30 (presizeAmount m2 243 10)).
  unfold m2, m1, m in *. lia.
Qed.

Theorem presize_loaded b G input pins returned s :
  LayoutOk G -> layoutTable G = checkerTable -> Apart b G ->
  PresizeEntry b G input pins returned s -> TotalImage b (dmem (machine s)) ->
  totalRun b (presizeSteps input pins)
    (PresizeResult b G (loaded input pins) (machine s)) s.
Proof.
  intros Layout Table Safe Entry Image.
  destruct (pe_at _ _ _ _ _ _ Entry) as [At Mem Bounds R15 Fuel Ret].
  pose proof (pe_bounds _ _ _ _ _ _ Entry) as Locals.
  destruct s as [d p]. cbn [pc] in At. subst p.
  rewrite <- presize_start.
  eapply (total_step b (bodySteps (loaded input pins)) _ d _ _ _ (total_op_0 b));
    [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  apply (presize_body_steps b G (loaded input pins) d (presizeReserved d) Layout Table Safe).
  constructor; [exact Mem|exact Locals|reflexivity|exact Ret|exact R15|
    reflexivity|reflexivity|exact Image|intros; reflexivity].
Qed.

End X64PresizeRun.
Print Assumptions X64PresizeRun.presize_steps_bounds.
Print Assumptions X64PresizeRun.presize_loaded.
