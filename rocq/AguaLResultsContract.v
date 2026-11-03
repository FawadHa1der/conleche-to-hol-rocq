(** Physical result ABI: the first six words use the result registers;
    further words occupy finite, separately owned table slots. The layout
    premises are byte-address separation and ownership facts. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership X64Frames X64RegFrame X64FullFrame X64Ownership
  AguaLCompilerLeaf AguaLCompileExpr AguaLCompileContext AguaLArgsContract AguaLResultRegisters.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership X64Frames X64RegFrame X64FullFrame X64Ownership
  AguaLCompilerLeaf AguaLCompileExpr AguaLCompileContext AguaLArgsContract AguaLResultRegisters.
Set Implicit Arguments.
Module AguaLResultsContract.
Definition resultAddr c d i := addr d (slot R15 (tResultOffset (tab c) i)).
Definition ResultAt c d i v := if (i<?maxRes)%nat then regs d (resReg i)=v else load 8 (dmem d) (resultAddr c d i)=Some (U v).
Definition resultMemory c d i n q := exists j,(i<=j<i+n)%nat /\ (maxRes<=j)%nat /\ region (resultAddr c d j) 8 q.
Definition resultRegisters i n r := oneReg RCX r \/ exists j,(i<=j<i+n)%nat /\ (j<maxRes)%nat /\ r=resReg j.
Record ResultLayout c d k limit : Prop := {
  result_owned : forall j,(maxRes<=j<limit)%nat -> exists old,load 8 (dmem d) (resultAddr c d j)=Some old;
  result_disjoint : forall j q,(maxRes<=j<limit)%nat -> (maxRes<=q<limit)%nat -> j<>q ->
    forall b,(b<8)%nat -> ~region (resultAddr c d j) 8 (offset (resultAddr c d q) b);
  result_input_disjoint : forall j q,(maxRes<=j<limit)%nat -> (q<k)%nat ->
    forall b,(b<8)%nat -> ~region (resultAddr c d j) 8 (offset (addr d (tmp (exprContext c) q)) b)
}.
Definition LoadResultsPre c d vs limit := SavedArgs (exprContext c) d 0 vs /\ ResultLayout c d (List.length vs) limit.
Record LoadResultsResult c d vs i n t : Prop := {
  results_frame : FullFrame (resultRegisters i n) (resultMemory c d i n) d t;
  results_values : forall j,(i<=j<i+n)%nat -> ResultAt c t j (nth j vs (W 0))
}.
Lemma result_registers_reserved i n : ~resultRegisters i n RSP /\ ~resultRegisters i n R15.
Proof.
  split; intros [Eq|[j [_ [_ Eq]]]]; try (unfold oneReg in Eq; discriminate);
    destruct (resReg_reserved j) as [SP [Table _]]; congruence.
Qed.
Lemma result_addr_frame c d t A B i : FullFrame A B d t -> ~A R15 -> resultAddr c t i=resultAddr c d i.
Proof. intros F Free; unfold resultAddr,addr,slot; cbn [base index displacement]; rewrite (full_regs F R15 Free); reflexivity. Qed.
Lemma result_tmp_frame c d t A B i : FullFrame A B d t -> ~A RSP ->
  addr t (tmp (exprContext c) i)=addr d (tmp (exprContext c) i).
Proof. intros F Free; unfold tmp,addr,slot; cbn [base index displacement]; rewrite (full_regs F RSP Free); reflexivity. Qed.
Lemma result_pre_frame c d t vs limit i n : (i+n<=limit)%nat -> LoadResultsPre c d vs limit ->
  FullFrame (resultRegisters i n) (resultMemory c d i n) d t -> Keeps d t -> LoadResultsPre c t vs limit.
Proof.
  intros Bound [Saved Layout] F K; destruct (result_registers_reserved i n) as [SP Table]; split.
  - intros j v V; rewrite (result_tmp_frame c _ F SP).
    replace (load 8 (dmem t) (addr d (tmp (exprContext c) (0+j)))) with
      (load 8 (dmem d) (addr d (tmp (exprContext c) (0+j)))); [apply Saved,V|].
    symmetry; apply load_ext; intros b B; apply (full_memory F); intros [q [Range [Mem R]]].
    eapply (@result_input_disjoint c d (List.length vs) limit Layout q j); [lia|apply nth_error_Some; rewrite V; discriminate|exact B|exact R].
  - constructor.
    + intros j J; rewrite (result_addr_frame c _ F Table); destruct (@result_owned c d (List.length vs) limit Layout j J) as [old Owned].
      eapply ownership_load; [exact K|exists old; exact Owned].
    + intros j q J Q Neq b B; rewrite !(result_addr_frame c _ F Table); eapply result_disjoint; eauto.
    + intros j q J Q b B; rewrite (result_addr_frame c _ F Table),(result_tmp_frame c _ F SP); eapply result_input_disjoint; eauto.
Qed.
Lemma result_frame_tail c d t u i n : FullFrame (resultRegisters i 1) (resultMemory c d i 1) d t ->
  FullFrame (resultRegisters (i+1) n) (resultMemory c t (i+1) n) t u ->
  FullFrame (resultRegisters i (Datatypes.S n)) (resultMemory c d i (Datatypes.S n)) d u.
Proof.
  intros F G; eapply full_weaken; [| |eapply full_trans; [exact F|exact G]].
  - intros r [[R|[j [J [Small Eq]]]]|[R|[j [J [Small Eq]]]]]; [left; exact R|right; exists j; repeat split; try lia; assumption|
      left; exact R|right; exists j; repeat split; try lia; assumption].
  - intros q [[j [J [Big R]]]|[j [J [Big R]]]]; exists j; repeat split; try lia; [exact R|].
    rewrite (result_addr_frame c _ F (proj2 (result_registers_reserved i 1))) in R; exact R.
Qed.
Print Assumptions result_pre_frame.
End AguaLResultsContract.
