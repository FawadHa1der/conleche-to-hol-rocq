(** Numeric execution of the three ceiling-to-power-of-two rounds.
    SHR leaves AF and, except at count one, OF unspecified. OR can also
    vary AF. Quantify over these flags while preserving exact effects. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CompilerBin
  X64PresizeBytes X64PresizeSmear X64PresizeFirst X64PresizeBodyBytes
  X64PresizeOps X64PresizeGroups X64PresizeReads X64PresizeState X64PresizeRound
  X64PresizeNumericBytes X64PresizeNumericGroups
  AguaL AguaLCompilerLeaf AguaLPhysicalLayout AguaLPow2AtLeast
  AguaLPresizeTables AguaCheckerTable.
Import ListNotations X64Words X64 X64Memory X64CompilerBin
  X64PresizeBytes X64PresizeSmear X64PresizeFirst X64PresizeBodyBytes
  X64PresizeOps X64PresizeGroups X64PresizeReads X64PresizeState X64PresizeRound
  X64PresizeNumericBytes X64PresizeNumericGroups
  AguaLCompilerLeaf AguaLPhysicalLayout AguaLPow2AtLeast AguaLPresizeTables.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64PresizeNumericRound.

Lemma paired_total_shift b d i w r k n Q :
  TotalCode b i w (Shift Shr (Reg r) (CImm k)) ->
  TotalImage b (dmem d) -> 0 < k < 64 ->
  (forall flags, TotalPath b n Q
     (State (setReg (setFlags d flags) r (evalBin BShr (regs d r) (W k)))
       (presizeOffset b (i+w)))) ->
  TotalPath b (Datatypes.S n) Q (State d (presizeOffset b i)).
Proof.
  intros Op Image Range Next.
  eapply (total_pair_step b _ _ d _ _ _ Op); [exact Image|].
  cbn [interp]. rewrite readReg64. cbn [shiftCount].
  assert (Positive : (k mod 64 =? 0) = false)
    by (rewrite Z.mod_small by lia; apply Z.eqb_neq; lia).
  unfold evalBin in Next. rewrite U_W, (Z.mod_small k wordModulus) in Next
    by (unfold wordModulus; lia).
  rewrite Positive. cbn [All]. intro af.
  destruct (k mod 64 =? 1).
  - rewrite writeReg64. apply Next.
  - cbn [All]. intro ofl. rewrite writeReg64. apply Next.
Qed.

Lemma paired_total_smear_group b d i w k n Q :
  TotalCode b i 3 (Mov64 (Reg RAX) (RM (Reg R13))) ->
  TotalCode b (i+3) w (Shift Shr (Reg RAX) (CImm k)) ->
  TotalCode b (i+3+w) 3 (Bin Or (Reg R13) (RM (Reg RAX))) ->
  0 < k < 64 -> TotalImage b (dmem d) ->
  (forall t, SmearFrame d t -> regs t R13 = smear (regs d R13) k ->
    TotalPath b n Q (State t (presizeOffset b (i+3+w+3)))) ->
  TotalPath b (3+n) Q (State d (presizeOffset b i)).
Proof.
  intros Move ShiftOp OrOp Range Bytes Next.
  eapply (total_pair_step b _ _ d _ _ _ Move); [exact Bytes|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  apply (paired_total_shift b (smearSource d) (i+3) w RAX k (1+n)%nat Q ShiftOp Bytes Range).
  intro f.
  eapply (total_pair_step b _ _ (smearShift d f k) _ _ _ OrOp); [exact Bytes|].
  cbn [interp]. rewrite readReg64. cbn [readOp]. rewrite readReg64.
  cbn [All]. intro af. rewrite writeReg64. cbn [All].
  pose (v := smear (regs d R13) k).
  pose (g := fromResult v false af false).
  exact (Next (smearUpdated d f g k) (smear_updated_frame d f g k) eq_refl).
Qed.

Inductive PairedTotalSeries b : nat -> nat -> list Z -> Prop :=
| paired_total_end i : PairedTotalSeries b i i []
| paired_total_cons i w j k ks :
    TotalCode b i 3 (Mov64 (Reg RAX) (RM (Reg R13))) ->
    TotalCode b (i+3) w (Shift Shr (Reg RAX) (CImm k)) ->
    TotalCode b (i+3+w) 3 (Bin Or (Reg R13) (RM (Reg RAX))) ->
    0 < k < 64 -> PairedTotalSeries b (i+3+w+3) j ks ->
    PairedTotalSeries b i j (k::ks).

Theorem paired_total_smear_series b i j ks n Q d :
  PairedTotalSeries b i j ks -> TotalImage b (dmem d) ->
  (forall t, SmearFrame d t -> regs t R13 = fold_left smear ks (regs d R13) ->
    TotalPath b n Q (State t (presizeOffset b j))) ->
  TotalPath b (List.length ks * 3 + n) Q (State d (presizeOffset b i)).
Proof.
  intros Series. revert d.
  induction Series as [i|i w j k ks Move ShiftOp OrOp Range Tail IH]; intros d Bytes Next.
  - apply (Next d); [constructor; reflexivity|reflexivity].
  - apply (paired_total_smear_group b d i w k (List.length ks * 3 + n)%nat Q Move ShiftOp OrOp Range Bytes).
    intros e Frame Step. apply IH.
    + rewrite (smear_memory _ _ Frame). exact Bytes.
    + intros t Keep Value. apply Next.
      * exact (smear_trans d e t Frame Keep).
      * cbn [fold_left]. now rewrite Value, Step.
Qed.

Record PairedRound b g start shift : Prop := {
  paired_round_length : TotalCode b start 7 (Mov64 (Reg R12) (RM (Mem (slot R15 1480))));
  paired_round_divide : TotalCode b (start+7) 4 (Shift Shr (Reg R12) (CImm shift));
  paired_round_range : 0 < shift < 64;
  paired_round_before : TotalCode b (start+7+4) 5 (Lea R13 (slot R12 (-1)));
  paired_round_smear : PairedTotalSeries b (start+7+4+5) (start+75) [1;2;4;8;16;32];
  paired_round_after : TotalCode b (start+75) 4 (Lea RBX (slot R13 1));
  paired_round_exit : (start+75+4 = pos g 0)%nat
}.

Lemma paired_app_round b : PairedRound b appGroup 4 6.
Proof.
  constructor;
    [exact (checked_op (total_op_4 b) eq_refl)|
     exact (checked_op (total_op_11 b) eq_refl)|lia|
     exact (checked_op (total_op_15 b) eq_refl)|
    |
     exact (checked_op (total_op_79 b) eq_refl)|reflexivity].
  eapply (paired_total_cons b 20 3);
    [exact (checked_op (total_op_20 b) eq_refl)|
     exact (checked_op (total_op_23 b) eq_refl)|
     exact (checked_op (total_op_26 b) eq_refl)|lia|].
  eapply (paired_total_cons b 29 4);
    [exact (checked_op (total_op_29 b) eq_refl)|
     exact (checked_op (total_op_32 b) eq_refl)|
     exact (checked_op (total_op_36 b) eq_refl)|lia|].
  eapply (paired_total_cons b 39 4);
    [exact (checked_op (total_op_39 b) eq_refl)|
     exact (checked_op (total_op_42 b) eq_refl)|
     exact (checked_op (total_op_46 b) eq_refl)|lia|].
  eapply (paired_total_cons b 49 4);
    [exact (checked_op (total_op_49 b) eq_refl)|
     exact (checked_op (total_op_52 b) eq_refl)|
     exact (checked_op (total_op_56 b) eq_refl)|lia|].
  eapply (paired_total_cons b 59 4);
    [exact (checked_op (total_op_59 b) eq_refl)|
     exact (checked_op (total_op_62 b) eq_refl)|
     exact (checked_op (total_op_66 b) eq_refl)|lia|].
  eapply (paired_total_cons b 69 4);
    [exact (checked_op (total_op_69 b) eq_refl)|
     exact (checked_op (total_op_72 b) eq_refl)|
     exact (checked_op (total_op_76 b) eq_refl)|lia|].
  constructor.
Qed.

Lemma paired_lam_round b : PairedRound b lamGroup 257 9.
Proof.
  constructor;
    [exact (checked_op (total_op_257 b) eq_refl)|
     exact (checked_op (total_op_264 b) eq_refl)|lia|
     exact (checked_op (total_op_268 b) eq_refl)|
    |
     exact (checked_op (total_op_332 b) eq_refl)|reflexivity].
  eapply (paired_total_cons b 273 3);
    [exact (checked_op (total_op_273 b) eq_refl)|
     exact (checked_op (total_op_276 b) eq_refl)|
     exact (checked_op (total_op_279 b) eq_refl)|lia|].
  eapply (paired_total_cons b 282 4);
    [exact (checked_op (total_op_282 b) eq_refl)|
     exact (checked_op (total_op_285 b) eq_refl)|
     exact (checked_op (total_op_289 b) eq_refl)|lia|].
  eapply (paired_total_cons b 292 4);
    [exact (checked_op (total_op_292 b) eq_refl)|
     exact (checked_op (total_op_295 b) eq_refl)|
     exact (checked_op (total_op_299 b) eq_refl)|lia|].
  eapply (paired_total_cons b 302 4);
    [exact (checked_op (total_op_302 b) eq_refl)|
     exact (checked_op (total_op_305 b) eq_refl)|
     exact (checked_op (total_op_309 b) eq_refl)|lia|].
  eapply (paired_total_cons b 312 4);
    [exact (checked_op (total_op_312 b) eq_refl)|
     exact (checked_op (total_op_315 b) eq_refl)|
     exact (checked_op (total_op_319 b) eq_refl)|lia|].
  eapply (paired_total_cons b 322 4);
    [exact (checked_op (total_op_322 b) eq_refl)|
     exact (checked_op (total_op_325 b) eq_refl)|
     exact (checked_op (total_op_329 b) eq_refl)|lia|].
  constructor.
Qed.

Lemma paired_all_round b : PairedRound b allGroup 520 10.
Proof.
  constructor;
    [exact (checked_op (total_op_520 b) eq_refl)|
     exact (checked_op (total_op_527 b) eq_refl)|lia|
     exact (checked_op (total_op_531 b) eq_refl)|
    |
     exact (checked_op (total_op_595 b) eq_refl)|reflexivity].
  eapply (paired_total_cons b 536 3);
    [exact (checked_op (total_op_536 b) eq_refl)|
     exact (checked_op (total_op_539 b) eq_refl)|
     exact (checked_op (total_op_542 b) eq_refl)|lia|].
  eapply (paired_total_cons b 545 4);
    [exact (checked_op (total_op_545 b) eq_refl)|
     exact (checked_op (total_op_548 b) eq_refl)|
     exact (checked_op (total_op_552 b) eq_refl)|lia|].
  eapply (paired_total_cons b 555 4);
    [exact (checked_op (total_op_555 b) eq_refl)|
     exact (checked_op (total_op_558 b) eq_refl)|
     exact (checked_op (total_op_562 b) eq_refl)|lia|].
  eapply (paired_total_cons b 565 4);
    [exact (checked_op (total_op_565 b) eq_refl)|
     exact (checked_op (total_op_568 b) eq_refl)|
     exact (checked_op (total_op_572 b) eq_refl)|lia|].
  eapply (paired_total_cons b 575 4);
    [exact (checked_op (total_op_575 b) eq_refl)|
     exact (checked_op (total_op_578 b) eq_refl)|
     exact (checked_op (total_op_582 b) eq_refl)|lia|].
  eapply (paired_total_cons b 585 4);
    [exact (checked_op (total_op_585 b) eq_refl)|
     exact (checked_op (total_op_588 b) eq_refl)|
     exact (checked_op (total_op_592 b) eq_refl)|lia|].
  constructor.
Qed.

Local Opaque evalBin smear.

Theorem paired_round_run b g G m origin d start shift n Q :
  PairedRound b g start shift -> layoutTable G = checkerTable -> Ready b G m origin d ->
  (forall t, Ready b G m origin t -> regs t RBX = presizeAmount m 243 shift ->
    TotalPath b n Q (State t (groupPC b g 0))) ->
  TotalPath b (22+n) Q (State d (presizeOffset b start)).
Proof.
  intros [Move Divide Range Before Series After Exit] Table Start Next.
  pose proof (pr_image _ _ _ _ _ Start) as Bytes.
  pose proof (presize_input_any G m d Table (pr_mem _ _ _ _ _ Start)
    (pr_r15 _ _ _ _ _ Start)) as Read.
  pose (x := AguaL.len8 m 243).
  eapply (total_pair_step b _ _ d _ _ _ Move); [exact Bytes|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U x).
  split; [exact Read|]. rewrite W_U, writeReg64. cbn [All].
  apply (paired_total_shift b (setReg d R12 x) (start+7) 4 R12 shift (20+n)%nat Q
    Divide Bytes Range).
  intro f.
  pose (quotient := evalBin BShr x (W shift)).
  pose (shifted := setReg (setFlags (setReg d R12 x) f) R12 quotient).
  eapply (total_pair_step b _ _ shifted _ _ _ Before); [exact Bytes|].
  cbn [interp All]. rewrite lea_before.
  pose (seed := setReg shifted R13 (evalBin BSub quotient (W 1))).
  assert (Seed : Ready b G m origin seed).
  { apply (ready_unchanged b G m origin d seed Start). constructor; reflexivity. }
  apply (paired_total_smear_series b (start+7+4+5) (start+75) [1;2;4;8;16;32] (1+n)%nat Q
    seed Series Bytes).
  intros t Keep Value. eapply (total_pair_step b n Q t _ _ _ After).
  - rewrite (smear_memory _ _ Keep). exact Bytes.
  - cbn [interp All]. unfold groupPC in Next. rewrite <- Exit in Next.
    apply Next.
    + exact (ready_unchanged b G m origin seed _ Seed (round_frame seed t Keep)).
    + cbn [setReg regs]. rewrite putReg_same, lea_after, Value. reflexivity.
Qed.

End X64PresizeNumericRound.
