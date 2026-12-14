(** Three copies of the same size calculation reload the input byte
    length after any preceding table updates. The decoder fetches from
    the full function image. The shift and OR steps quantify over every
    undefined flag choice, including when the initial quotient is zero. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CompilerBin
  X64PresizeBytes X64PresizeSmear X64PresizeFirst X64PresizeBodyBytes
  X64PresizeOps X64PresizeGroups X64PresizeReads X64PresizeState
  AguaL AguaLCompilerLeaf AguaLPhysicalLayout AguaLPow2AtLeast
  AguaLPresizeTables AguaCheckerTable.
Import ListNotations X64Words X64 X64Memory X64CompilerBin
  X64PresizeBytes X64PresizeSmear X64PresizeFirst X64PresizeBodyBytes
  X64PresizeOps X64PresizeGroups X64PresizeReads X64PresizeState
  AguaLCompilerLeaf AguaLPhysicalLayout AguaLPow2AtLeast AguaLPresizeTables.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64PresizeRound.

Lemma total_shift b d i w r k n Q :
  TotalEncoding b i w (Shift Shr (Reg r) (CImm k)) ->
  TotalImage b (dmem d) -> 0 < k < 64 ->
  (forall flags, totalRun b n Q
     (State (setReg (setFlags d flags) r (evalBin BShr (regs d r) (W k)))
       (presizeOffset b (i+w)))) ->
  totalRun b (Datatypes.S n) Q (State d (presizeOffset b i)).
Proof.
  intros Op Image Range Next.
  eapply (total_step b _ _ d _ _ _ Op); [exact Image|].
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

Lemma total_smear_group b d i w k n Q :
  TotalEncoding b i 3 (Mov64 (Reg RAX) (RM (Reg R13))) ->
  TotalEncoding b (i+3) w (Shift Shr (Reg RAX) (CImm k)) ->
  TotalEncoding b (i+3+w) 3 (Bin Or (Reg R13) (RM (Reg RAX))) ->
  0 < k < 64 -> TotalImage b (dmem d) ->
  (forall t, SmearFrame d t -> regs t R13 = smear (regs d R13) k ->
    totalRun b n Q (State t (presizeOffset b (i+3+w+3)))) ->
  totalRun b (3+n) Q (State d (presizeOffset b i)).
Proof.
  intros Move ShiftOp OrOp Range Bytes Next.
  eapply (total_step b _ _ d _ _ _ Move); [exact Bytes|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  apply (total_shift b (smearSource d) (i+3) w RAX k (1+n)%nat Q ShiftOp Bytes Range).
  intro f.
  eapply (total_step b _ _ (smearShift d f k) _ _ _ OrOp); [exact Bytes|].
  cbn [interp]. rewrite readReg64. cbn [readOp]. rewrite readReg64.
  cbn [All]. intro af. rewrite writeReg64. cbn [All].
  pose (v := smear (regs d R13) k).
  pose (g := fromResult v false af false).
  exact (Next (smearUpdated d f g k) (smear_updated_frame d f g k) eq_refl).
Qed.

Inductive TotalSeries b : nat -> nat -> list Z -> Prop :=
| total_end i : TotalSeries b i i []
| total_cons i w j k ks :
    TotalEncoding b i 3 (Mov64 (Reg RAX) (RM (Reg R13))) ->
    TotalEncoding b (i+3) w (Shift Shr (Reg RAX) (CImm k)) ->
    TotalEncoding b (i+3+w) 3 (Bin Or (Reg R13) (RM (Reg RAX))) ->
    0 < k < 64 -> TotalSeries b (i+3+w+3) j ks ->
    TotalSeries b i j (k::ks).

Theorem total_smear_series b i j ks n Q d :
  TotalSeries b i j ks -> TotalImage b (dmem d) ->
  (forall t, SmearFrame d t -> regs t R13 = fold_left smear ks (regs d R13) ->
    totalRun b n Q (State t (presizeOffset b j))) ->
  totalRun b (List.length ks * 3 + n) Q (State d (presizeOffset b i)).
Proof.
  intros Series. revert d.
  induction Series as [i|i w j k ks Move ShiftOp OrOp Range Tail IH]; intros d Bytes Next.
  - apply (Next d); [constructor; reflexivity|reflexivity].
  - apply (total_smear_group b d i w k (List.length ks * 3 + n)%nat Q Move ShiftOp OrOp Range Bytes).
    intros e Frame Step. apply IH.
    + rewrite (smear_memory _ _ Frame). exact Bytes.
    + intros t Keep Value. apply Next.
      * exact (smear_trans d e t Frame Keep).
      * cbn [fold_left]. now rewrite Value, Step.
Qed.

Record Round b g start shift : Prop := {
  round_length : TotalEncoding b start 7 (Mov64 (Reg R12) (RM (Mem (slot R15 1480))));
  round_divide : TotalEncoding b (start+7) 4 (Shift Shr (Reg R12) (CImm shift));
  round_range : 0 < shift < 64;
  round_before : TotalEncoding b (start+7+4) 5 (Lea R13 (slot R12 (-1)));
  round_smear : TotalSeries b (start+7+4+5) (start+75) [1;2;4;8;16;32];
  round_after : TotalEncoding b (start+75) 4 (Lea RBX (slot R13 1));
  round_exit : (start+75+4 = pos g 0)%nat
}.

Lemma app_round b : Round b appGroup 4 6.
Proof.
  constructor; [exact (total_op_4 b)|exact (total_op_11 b)|lia|exact (total_op_15 b)|
    |exact (total_op_79 b)|reflexivity].
  eapply (total_cons b 20 3); [exact (total_op_20 b)|exact (total_op_23 b)|exact (total_op_26 b)|lia|].
  eapply (total_cons b 29 4); [exact (total_op_29 b)|exact (total_op_32 b)|exact (total_op_36 b)|lia|].
  eapply (total_cons b 39 4); [exact (total_op_39 b)|exact (total_op_42 b)|exact (total_op_46 b)|lia|].
  eapply (total_cons b 49 4); [exact (total_op_49 b)|exact (total_op_52 b)|exact (total_op_56 b)|lia|].
  eapply (total_cons b 59 4); [exact (total_op_59 b)|exact (total_op_62 b)|exact (total_op_66 b)|lia|].
  eapply (total_cons b 69 4); [exact (total_op_69 b)|exact (total_op_72 b)|exact (total_op_76 b)|lia|].
  constructor.
Qed.

Lemma lam_round b : Round b lamGroup 257 9.
Proof.
  constructor; [exact (total_op_257 b)|exact (total_op_264 b)|lia|exact (total_op_268 b)|
    |exact (total_op_332 b)|reflexivity].
  eapply (total_cons b 273 3); [exact (total_op_273 b)|exact (total_op_276 b)|exact (total_op_279 b)|lia|].
  eapply (total_cons b 282 4); [exact (total_op_282 b)|exact (total_op_285 b)|exact (total_op_289 b)|lia|].
  eapply (total_cons b 292 4); [exact (total_op_292 b)|exact (total_op_295 b)|exact (total_op_299 b)|lia|].
  eapply (total_cons b 302 4); [exact (total_op_302 b)|exact (total_op_305 b)|exact (total_op_309 b)|lia|].
  eapply (total_cons b 312 4); [exact (total_op_312 b)|exact (total_op_315 b)|exact (total_op_319 b)|lia|].
  eapply (total_cons b 322 4); [exact (total_op_322 b)|exact (total_op_325 b)|exact (total_op_329 b)|lia|].
  constructor.
Qed.

Lemma all_round b : Round b allGroup 520 10.
Proof.
  constructor; [exact (total_op_520 b)|exact (total_op_527 b)|lia|exact (total_op_531 b)|
    |exact (total_op_595 b)|reflexivity].
  eapply (total_cons b 536 3); [exact (total_op_536 b)|exact (total_op_539 b)|exact (total_op_542 b)|lia|].
  eapply (total_cons b 545 4); [exact (total_op_545 b)|exact (total_op_548 b)|exact (total_op_552 b)|lia|].
  eapply (total_cons b 555 4); [exact (total_op_555 b)|exact (total_op_558 b)|exact (total_op_562 b)|lia|].
  eapply (total_cons b 565 4); [exact (total_op_565 b)|exact (total_op_568 b)|exact (total_op_572 b)|lia|].
  eapply (total_cons b 575 4); [exact (total_op_575 b)|exact (total_op_578 b)|exact (total_op_582 b)|lia|].
  eapply (total_cons b 585 4); [exact (total_op_585 b)|exact (total_op_588 b)|exact (total_op_592 b)|lia|].
  constructor.
Qed.

Local Opaque evalBin smear.

Lemma round_frame d t : SmearFrame d t ->
  Unchanged d (setReg t RBX (addr t (slot R13 1))).
Proof.
  intros [Mem Vec Keep]. constructor.
  - exact Mem.
  - exact Vec.
  - change (regs t RSP = regs d RSP). apply Keep; discriminate.
  - change (regs t R14 = regs d R14). apply Keep; discriminate.
  - change (regs t R15 = regs d R15). apply Keep; discriminate.
Qed.

Theorem round_run b g G m origin d start shift n Q :
  Round b g start shift -> layoutTable G = checkerTable -> Ready b G m origin d ->
  (forall t, Ready b G m origin t -> regs t RBX = presizeAmount m 243 shift ->
    totalRun b n Q (State t (groupPC b g 0))) ->
  totalRun b (22+n) Q (State d (presizeOffset b start)).
Proof.
  intros [Move Divide Range Before Series After Exit] Table Start Next.
  pose proof (pr_image _ _ _ _ _ Start) as Bytes.
  pose proof (presize_input_any G m d Table (pr_mem _ _ _ _ _ Start)
    (pr_r15 _ _ _ _ _ Start)) as Read.
  pose (x := AguaL.len8 m 243).
  eapply (total_step b _ _ d _ _ _ Move); [exact Bytes|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U x).
  split; [exact Read|]. rewrite W_U, writeReg64. cbn [All].
  apply (total_shift b (setReg d R12 x) (start+7) 4 R12 shift (20+n)%nat Q
    Divide Bytes Range).
  intro f.
  pose (quotient := evalBin BShr x (W shift)).
  pose (shifted := setReg (setFlags (setReg d R12 x) f) R12 quotient).
  eapply (total_step b _ _ shifted _ _ _ Before); [exact Bytes|].
  cbn [interp All]. rewrite lea_before.
  pose (seed := setReg shifted R13 (evalBin BSub quotient (W 1))).
  assert (Seed : Ready b G m origin seed).
  { apply (ready_unchanged b G m origin d seed Start). constructor; reflexivity. }
  apply (total_smear_series b (start+7+4+5) (start+75) [1;2;4;8;16;32] (1+n)%nat Q
    seed Series Bytes).
  intros t Keep Value. eapply (total_step b n Q t _ _ _ After).
  - rewrite (smear_memory _ _ Keep). exact Bytes.
  - cbn [interp All]. unfold groupPC in Next. rewrite <- Exit in Next.
    apply Next.
    + exact (ready_unchanged b G m origin seed _ Seed (round_frame seed t Keep)).
    + cbn [setReg regs]. rewrite putReg_same, lea_after, Value. reflexivity.
Qed.

End X64PresizeRound.
Print Assumptions X64PresizeRound.app_round.
Print Assumptions X64PresizeRound.lam_round.
Print Assumptions X64PresizeRound.all_round.
Print Assumptions X64PresizeRound.round_run.
