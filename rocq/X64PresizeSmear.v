(** The six MOV/SHR/OR groups implement the staged fold over
    [1;2;4;8;16;32]. No defined value for AF or OF is assumed. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64CompilerBin X64PresizeBytes
  AguaLPow2AtLeast AguaLCompilerLeaf.
Import ListNotations X64Words X64 X64CompilerBin X64PresizeBytes
  AguaLPow2AtLeast AguaLCompilerLeaf.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64PresizeSmear.

Record SmearFrame d t : Prop := {
  smear_memory : dmem t = dmem d;
  smear_vectors : zmms t = zmms d;
  smear_regs : forall r, r <> RAX -> r <> R13 -> regs t r = regs d r
}.

Lemma smear_trans d s t : SmearFrame d s -> SmearFrame s t -> SmearFrame d t.
Proof.
  intros [M V R] [M' V' R']. constructor.
  - now rewrite M'.
  - now rewrite V'.
  - intros r A B. now rewrite R', R by assumption.
Qed.

Lemma presize_shift b d i w r k n Q :
  PresizeEncoding b i w (Shift Shr (Reg r) (CImm k)) ->
  PresizeImage b (dmem d) -> 0 < k < 64 ->
  (forall flags, presizeRun b n Q
     (State (setReg (setFlags d flags) r (evalBin BShr (regs d r) (W k)))
       (presizeOffset b (i+w)))) ->
  presizeRun b (Datatypes.S n) Q (State d (presizeOffset b i)).
Proof.
  intros Op Image Range Next.
  eapply (presize_step b _ _ d _ _ _ Op); [exact Image|].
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

Definition smearSource d := setReg d RAX (regs d R13).
Definition smearShift d f k :=
  setReg (setFlags (smearSource d) f) RAX (evalBin BShr (regs d R13) (W k)).
Definition smearUpdated d f g k :=
  setReg (setFlags (smearShift d f k) g) R13 (smear (regs d R13) k).

Lemma smear_updated_frame d f g k : SmearFrame d (smearUpdated d f g k).
Proof.
  constructor; try reflexivity. intros r A B.
  unfold smearUpdated, smearShift, smearSource. cbn [regs setFlags setReg].
  now repeat rewrite putReg_other by assumption.
Qed.

Lemma smear_group b d i w k n Q :
  PresizeEncoding b i 3 (Mov64 (Reg RAX) (RM (Reg R13))) ->
  PresizeEncoding b (i+3) w (Shift Shr (Reg RAX) (CImm k)) ->
  PresizeEncoding b (i+3+w) 3 (Bin Or (Reg R13) (RM (Reg RAX))) ->
  0 < k < 64 -> PresizeImage b (dmem d) ->
  (forall t, SmearFrame d t -> regs t R13 = smear (regs d R13) k ->
    presizeRun b n Q (State t (presizeOffset b (i+3+w+3)))) ->
  presizeRun b (3+n) Q (State d (presizeOffset b i)).
Proof.
  intros Move ShiftOp OrOp Range Bytes Next.
  eapply (presize_step b _ _ d _ _ _ Move); [exact Bytes|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  apply (presize_shift b (smearSource d) (i+3) w RAX k (1+n)%nat Q ShiftOp Bytes Range).
  intro f.
  eapply (presize_step b _ _ (smearShift d f k) _ _ _ OrOp); [exact Bytes|].
  cbn [interp]. rewrite readReg64. cbn [readOp]. rewrite readReg64.
  cbn [All]. intro af. rewrite writeReg64. cbn [All].
  pose (v := smear (regs d R13) k).
  pose (g := fromResult v false af false).
  exact (Next (smearUpdated d f g k) (smear_updated_frame d f g k) eq_refl).
Qed.

Inductive SmearSeries b : nat -> nat -> list Z -> Prop :=
| series_end i : SmearSeries b i i []
| series_step i w j k ks :
    PresizeEncoding b i 3 (Mov64 (Reg RAX) (RM (Reg R13))) ->
    PresizeEncoding b (i+3) w (Shift Shr (Reg RAX) (CImm k)) ->
    PresizeEncoding b (i+3+w) 3 (Bin Or (Reg R13) (RM (Reg RAX))) ->
    0 < k < 64 -> SmearSeries b (i+3+w+3) j ks ->
    SmearSeries b i j (k::ks).

Theorem smear_series b i j ks n Q d :
  SmearSeries b i j ks -> PresizeImage b (dmem d) ->
  (forall t, SmearFrame d t -> regs t R13 = fold_left smear ks (regs d R13) ->
    presizeRun b n Q (State t (presizeOffset b j))) ->
  presizeRun b (List.length ks * 3 + n) Q (State d (presizeOffset b i)).
Proof.
  intros Series. revert d.
  induction Series as [i|i w j k ks Move ShiftOp OrOp Range Tail IH]; intros d Bytes Next.
  - apply (Next d); [constructor; reflexivity|reflexivity].
  - apply (smear_group b d i w k (List.length ks * 3 + n)%nat Q Move ShiftOp OrOp Range Bytes).
    intros e Frame Step. apply IH.
    + rewrite (smear_memory _ _ Frame). exact Bytes.
    + intros t Keep Value. apply Next.
      * exact (smear_trans d e t Frame Keep).
      * cbn [fold_left]. now rewrite Value, Step.
Qed.

Lemma first_series b : SmearSeries b 20 79 [1;2;4;8;16;32].
Proof.
  eapply (series_step b 20 3); [exact (presize_op_20 b)|exact (presize_op_23 b)|exact (presize_op_26 b)|lia|].
  eapply (series_step b 29 4); [exact (presize_op_29 b)|exact (presize_op_32 b)|exact (presize_op_36 b)|lia|].
  eapply (series_step b 39 4); [exact (presize_op_39 b)|exact (presize_op_42 b)|exact (presize_op_46 b)|lia|].
  eapply (series_step b 49 4); [exact (presize_op_49 b)|exact (presize_op_52 b)|exact (presize_op_56 b)|lia|].
  eapply (series_step b 59 4); [exact (presize_op_59 b)|exact (presize_op_62 b)|exact (presize_op_66 b)|lia|].
  eapply (series_step b 69 4); [exact (presize_op_69 b)|exact (presize_op_72 b)|exact (presize_op_76 b)|lia|].
  constructor.
Qed.
End X64PresizeSmear.
Print Assumptions X64PresizeSmear.smear_series.
Print Assumptions X64PresizeSmear.first_series.
