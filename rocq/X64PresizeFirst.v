(** Starting at the concrete presize_tables call target, reserve five
    words and compute the first proposed table size. This calculation
    includes both modular LEAs, even for inputs shorter than 64 bytes. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64CompilerBin
  X64CheckAPinBytes X64PinLoopExit X64PresizeBytes X64PresizeFrame X64PresizeSmear
  AguaL AguaLCompilerLeaf AguaLPhysicalLayout AguaLAbiInitialHeap
  AguaLCheckLoadedCapacity AguaLPow2AtLeast AguaLPresizeTables.
Import ListNotations X64Words X64 X64Proofs X64Memory X64CompilerBin
  X64CheckAPinBytes X64PinLoopExit X64PresizeBytes X64PresizeFrame X64PresizeSmear
  AguaLCompilerLeaf AguaLPhysicalLayout AguaLAbiInitialHeap
  AguaLCheckLoadedCapacity AguaLPow2AtLeast AguaLPresizeTables.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64PresizeFirst.

Lemma lea_before d r :
  addr d (slot r (-1)) = evalBin BSub (regs d r) (W 1).
Proof.
  change (W (U (regs d r) + -1 + 0) = W (U (regs d r) - 1)). f_equal. lia.
Qed.

Lemma lea_after d r :
  addr d (slot r 1) = evalBin BAdd (regs d r) (W 1).
Proof.
  change (W (U (regs d r) + 1 + 0) = W (U (regs d r) + 1)). now rewrite Z.add_0_r.
Qed.

Definition scaled x := evalBin BShr x (W 6).
Definition sizeLoaded d x := setReg (presizeReserved d) R12 x.
Definition sizeShifted d x f := setReg (setFlags (sizeLoaded d x) f) R12 (scaled x).
Definition sizeSeed d x f := setReg (sizeShifted d x f) R13 (evalBin BSub (scaled x) (W 1)).
Local Opaque scaled evalBin smear.

Lemma presize_seed b d x n Q :
  PresizeImage b (dmem d) ->
  load 8 (dmem (presizeReserved d)) (addr (presizeReserved d) (slot R15 1480)) =
    Some (U x) ->
  (forall f, presizeRun b n Q (State (sizeSeed d x f) (presizeOffset b 20))) ->
  presizeRun b (4+n) Q (State d (presizePC b)).
Proof.
  intros Image Read Next.
  assert (Bytes : PresizeImage b (dmem (presizeReserved d))) by exact Image.
  rewrite <- presize_start.
  eapply (presize_step b _ _ d _ _ _ (presize_op_0 b)); [exact Image|].
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (presize_step b _ _ (presizeReserved d) _ _ _ (presize_op_4 b)); [exact Bytes|].
  cbn [interp readOp readRM]. apply readMem_wp. exists (U x).
  split; [exact Read|]. rewrite W_U, writeReg64. cbn [All].
  apply (presize_shift b (sizeLoaded d x) 11 4 R12 6 (1+n)%nat Q
    (presize_op_11 b) Bytes ltac:(lia)).
  intro f.
  eapply (presize_step b _ _ (sizeShifted d x f) _ _ _ (presize_op_15 b)); [exact Bytes|].
  cbn [interp]. rewrite lea_before. exact (Next f).
Qed.

Record FirstAmount b d x s : Prop := {
  first_pc : pc s = presizeOffset b 83;
  first_value : regs (machine s) RBX = pow2Result (scaled x);
  first_divided : regs (machine s) R12 = scaled x;
  first_mask : regs (machine s) R13 = pow2Smeared (scaled x);
  first_frame : forall r, r <> RAX -> r <> RBX -> r <> R12 -> r <> R13 ->
    regs (machine s) r = regs (presizeReserved d) r;
  first_mem : dmem (machine s) = dmem d;
  first_zmms : zmms (machine s) = zmms d
}.

Lemma presize_finish b d x f t :
  SmearFrame (sizeSeed d x f) t ->
  regs t R13 = pow2Smeared (scaled x) ->
  FirstAmount b d x (State (setReg t RBX (addr t (slot R13 1))) (presizeOffset b 83)).
Proof.
  intros [Mem Vectors Keep] Value. constructor; cbn [pc machine].
  - reflexivity.
  - cbn [setReg regs]. rewrite putReg_same, lea_after, Value. reflexivity.
  - change (regs t R12 = scaled x). rewrite Keep by discriminate. reflexivity.
  - exact Value.
  - intros r A B C D. cbn [setReg regs]. rewrite putReg_other by exact B.
    rewrite (Keep r A D). unfold sizeSeed, sizeShifted, sizeLoaded.
    cbn [regs setReg setFlags]. now repeat rewrite putReg_other by assumption.
  - exact Mem.
  - exact Vectors.
Qed.

Theorem presize_amount b d x :
  PresizeImage b (dmem d) ->
  load 8 (dmem (presizeReserved d)) (addr (presizeReserved d) (slot R15 1480)) =
    Some (U x) ->
  presizeRun b 23 (FirstAmount b d x) (State d (presizePC b)).
Proof.
  intros Bytes Read.
  apply (presize_seed b d x 19 (FirstAmount b d x) Bytes Read).
  intro f. pose (seed := sizeSeed d x f).
  apply (smear_series b 20 79 [1;2;4;8;16;32] 1 (FirstAmount b d x)
    seed (first_series b) Bytes).
  intros t Kept Value.
  eapply (presize_step b _ _ t _ _ _ (presize_op_79 b)).
  - rewrite (smear_memory _ _ Kept). exact Bytes.
  - exact (presize_finish b d x f t Kept Value).
Qed.

Lemma input_length_word input pins :
  AguaL.len8 (loaded input pins) 243 = address (List.length input).
Proof.
  unfold AguaL.len8. change 243%nat with inputArray.
  rewrite loaded_input. reflexivity.
Qed.

Definition AmountReady b input pins d s :=
  FirstAmount b d (address (List.length input)) s /\
  regs (machine s) RBX = presizeAmount (loaded input pins) 243 6.

Local Transparent scaled.
Theorem first_amount_loaded b G input pins returned s :
  PresizeEntry b G input pins returned s -> PresizeImage b (dmem (machine s)) ->
  presizeRun b 23 (AmountReady b input pins (machine s)) s.
Proof.
  intros Entry Bytes.
  pose proof (presize_target _ _ _ _ (pe_at _ _ _ _ _ _ Entry)) as At.
  pose proof (pe_length _ _ _ _ _ _ Entry) as Read.
  destruct s as [d pc0]. cbn [pc] in At. subst pc0.
  enough (Map : forall n u, presizeRun b n (FirstAmount b d (address (List.length input))) u ->
       presizeRun b n (AmountReady b input pins d) u).
  { apply Map. exact (presize_amount b d (address (List.length input)) Bytes Read). }
  induction n as [|n IH]; intros u Run.
  - split; [exact Run|]. unfold presizeAmount. rewrite input_length_word.
    exact (first_value _ _ _ _ Run).
  - cbn [presizeRun] in Run |- *. eapply All_mono; [exact IH|exact Run].
Qed.
End X64PresizeFirst.
Print Assumptions X64PresizeFirst.first_amount_loaded.
