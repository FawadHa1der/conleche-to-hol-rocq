(** Compose all three variable-cost updates with the stack prologue
    and RET. In particular +790 skips +792. The latter is also checked
    against the numeric decoder, without charging it to the path. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64CompilerBin X64PinLoopExit
  X64PresizeBytes X64PresizeBodyBytes X64PresizeOps X64PresizeFrame X64PresizeGroups
  X64PresizeReads X64PresizeState X64PresizeReturn X64PresizeRound X64PresizeUpdate
  X64PresizeRun X64PresizeNumericBytes X64PresizeNumericGroups X64PresizeNumericRound
  X64PresizeNumericWrite X64StoreNumericSplit X64AlignedPrefix
  AguaLStackFrames AguaLPhysicalLayout AguaLPhysicalMemory AguaLConsPresize
  AguaLPresizeTables AguaLCheckLoadedCapacity AguaLCheckLoadedPresize AguaCheckerTable.
Import ListNotations X64Words X64 X64CompilerBin X64PinLoopExit
  X64PresizeBytes X64PresizeBodyBytes X64PresizeOps X64PresizeFrame X64PresizeGroups
  X64PresizeReads X64PresizeState X64PresizeReturn X64PresizeRound X64PresizeUpdate
  X64PresizeRun X64PresizeNumericBytes X64PresizeNumericGroups X64PresizeNumericRound
  X64PresizeNumericWrite X64StoreNumericSplit X64AlignedPrefix
  AguaLStackFrames AguaLPhysicalLayout AguaLPhysicalMemory AguaLConsPresize
  AguaLPresizeTables AguaLCheckLoadedCapacity AguaLCheckLoadedPresize.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64PresizeNumericReturn.

Lemma skipped_clear b : TotalCode b 792 7 (Mov64 (Reg RAX) (Imm 0)).
Proof. exact (checked_op (total_op_792 b) eq_refl). Qed.

Theorem paired_presize_return_steps b origin d (Q : state -> Prop) :
  TotalImage b (dmem d) ->
  regs d RSP = sub (regs origin RSP) (W 40) ->
  load 8 (dmem d) (regs origin RSP) = Some (U (afterPresizeCall b)) ->
  Q (State (presizeReturned d) (afterPresizeCall b)) ->
  TotalPath b 4 Q (State d (presizeOffset b 783)).
Proof.
  intros Image Stack Read Next.
  eapply (total_pair_step b _ _ d _ _ _ (checked_op (total_op_783 b) eq_refl)); [exact Image|].
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply (total_pair_step b _ _ (setReg d RAX (W 0)) _ _ _ (checked_op (total_op_790 b) (total_local_dest b 790 2 Jump ".Lca_presize_tables_0R" 7 799 eq_refl eq_refl))); [exact Image|].
  change (TotalPath b 2 Q (State (setReg d RAX (W 0)) (presizeOffset b 799))).
  eapply (total_pair_step b _ _ (setReg d RAX (W 0)) _ _ _ (checked_op (total_op_799 b) eq_refl)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (total_pair_step b _ _ (presizeReleased d) _ _ _ (checked_op (total_op_803 b) eq_refl)); [exact Image|].
  cbn [interp]. apply readMem_wp. exists (U (afterPresizeCall b)). split.
  - rewrite (presize_released_stack origin d Stack). exact Read.
  - rewrite W_U. exact Next.
Qed.

Local Opaque TotalPath presizeAmount presizeMem loaded checkerTable updateSteps.

Lemma paired_part_run b g G m origin d start shift n Q :
  PairedRound b g start shift -> PairedGroup b g ->
  LayoutOk G -> layoutTable G = checkerTable -> Apart b G ->
  PresizeSlot G (gArray g) (gLen g) (gBase g) -> Ready b G m origin d ->
  (forall t, Ready b G (partMem m (gArray g) shift) origin t ->
    TotalPath b n Q (State t (groupPC b g 38))) ->
  TotalPath b (partSteps m (gArray g) shift + n) Q (State d (presizeOffset b start)).
Proof.
  intros R Ops Layout Table Safe Slot Start Next.
  unfold partSteps. rewrite <- Nat.add_assoc.
  apply (paired_round_run b g G m origin d start shift _ Q R Table Start).
  intros t Keep Value.
  exact (paired_update_run b g G m origin t (presizeAmount m 243 shift) n Q
    Ops Layout Safe Keep Slot Value Next).
Qed.

Theorem paired_presize_body_steps b G m origin d :
  LayoutOk G -> layoutTable G = checkerTable -> Apart b G ->
  Ready b G m origin d ->
  TotalPath b (bodySteps m) (PresizeResult b G m origin) (State d (presizeOffset b 4)).
Proof.
  intros Layout Table Safe Start.
  pose (Q := PresizeResult b G m origin).
  pose (m1 := partMem m 5 6). pose (m2 := partMem m1 28 9).
  apply (paired_part_run b appGroup G m origin d 4 6
    (partSteps m1 28 9 + (partSteps m2 30 10 + 4))%nat Q (paired_app_round b)
    (paired_app_group b) Layout Table Safe (app_slot G Table) Start).
  intros t T.
  apply (paired_part_run b lamGroup G m1 origin t 257 9 (partSteps m2 30 10 + 4)%nat Q
    (paired_lam_round b) (paired_lam_group b) Layout Table Safe (lam_slot G Table) T).
  intros u E.
  apply (paired_part_run b allGroup G m2 origin u 520 10 4 Q (paired_all_round b)
    (paired_all_group b) Layout Table Safe (forall_slot G Table) E).
  intros v V.
  change (Ready b G (partMem (partMem (partMem m 5 6) 28 9) 30 10) origin v) in V.
  rewrite parts_mem in V.
  destruct V as [Mem Bounds SP Ret TableV Fuel Vec Code Frame].
  apply (paired_presize_return_steps b origin v Q Code SP Ret).
  pose proof (presize_return_fields b origin v SP) as Exit.
  constructor; [exact Mem|exact Frame|reflexivity|reflexivity|
    exact (presize_return_stack _ _ _ _ Exit)|exact TableV|exact Fuel|exact Vec|exact Code].
Qed.

Theorem paired_presize_loaded b G input pins returned s :
  LayoutOk G -> layoutTable G = checkerTable -> Apart b G ->
  PresizeEntry b G input pins returned s -> TotalImage b (dmem (machine s)) ->
  TotalPath b (presizeSteps input pins)
    (PresizeResult b G (loaded input pins) (machine s)) s.
Proof.
  intros Layout Table Safe Entry Image.
  destruct (pe_at _ _ _ _ _ _ Entry) as [At Mem Bounds R15 Fuel Ret].
  pose proof (pe_bounds _ _ _ _ _ _ Entry) as Locals.
  destruct s as [d p]. cbn [pc] in At. subst p.
  rewrite <- presize_start.
  eapply (total_pair_step b (bodySteps (loaded input pins)) _ d _ _ _ (checked_op (total_op_0 b) eq_refl));
    [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  apply (paired_presize_body_steps b G (loaded input pins) d (presizeReserved d) Layout Table Safe).
  constructor; [exact Mem|exact Locals|reflexivity|exact Ret|exact R15|
    reflexivity|reflexivity|exact Image|intros; reflexivity].
Qed.

Theorem aligned_presize b G input pins returned s :
  TotalFits b -> LayoutOk G -> layoutTable G = checkerTable -> Apart b G ->
  PresizeEntry b G input pins returned s -> TotalImage b (dmem (machine s)) ->
  Aligned (totalTick b) (InText b) (presizeSteps input pins)
    (PresizeResult b G (loaded input pins) (machine s)) s.
Proof.
  intros Fits Layout Table Safe Entry Image.
  exact (presize_aligned b _ _ s Fits
    (paired_presize_loaded b G input pins returned s Layout Table Safe Entry Image)).
Qed.
End X64PresizeNumericReturn.
