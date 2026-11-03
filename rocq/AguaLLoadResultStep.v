(** One exact loadRes iteration, including table-backed results and zero
    padding. The two-instruction memory case reads the stack value into RCX
    and stores its eight concrete bytes in the result table. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout X64Memory X64Hoare X64Frames X64RegFrame X64FullFrame
  AguaLCompilerLeaf AguaLOperands AguaLCompileExpr AguaLGenObserve AguaLGenContract AguaLCompileContext AguaLCompileValues
  AguaLArgsContract AguaLWordStorePrimitive AguaLResultRegisters AguaLResultsContract.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout X64Memory X64Hoare X64Frames X64RegFrame X64FullFrame
  AguaLCompilerLeaf AguaLOperands AguaLCompileExpr AguaLGenObserve AguaLGenContract AguaLCompileContext AguaLCompileValues
  AguaLArgsContract AguaLWordStorePrimitive AguaLResultRegisters AguaLResultsContract.
Set Implicit Arguments.
Module AguaLLoadResultStep.
Definition resultSource c k i := if (i<?k)%nat then RM (Mem (tmp (exprContext c) i)) else Imm 0.
Definition loadResultOne c k i := if (i<?maxRes)%nat then [Instruction (Mov64 (Reg (resReg i)) (resultSource c k i))]
  else if (i<?k)%nat then [movRM RCX (tmp (exprContext c) i);movMR (slot R15 (tResultOffset (tab c) i)) RCX]
  else [Instruction (Mov64 (Mem (slot R15 (tResultOffset (tab c) i))) (Imm 0))].
Lemma loadRes_factor c k i n : loadRes c k i (Datatypes.S n)=loadResultOne c k i++loadRes c k (i+1) n.
Proof. unfold loadResultOne,resultSource; cbn [loadRes]; destruct (i<?maxRes)%nat,(i<?k)%nat; reflexivity. Qed.
Lemma resultSource_value c d vs i : SavedArgs (exprContext c) d 0 vs ->
  operandValue d (resultSource c (List.length vs) i)=Some (nth i vs (W 0)).
Proof.
  intro Saved; unfold resultSource; destruct (i<?List.length vs)%nat eqn:Small.
  - apply Nat.ltb_lt in Small.
    pose proof (Saved i (nth i vs (W 0)) (nth_error_nth' vs (W 0) Small)) as Load.
    cbn [Nat.add] in Load; change (option_map W (load 8 (dmem d) (addr d (tmp (exprContext c) i)))=Some (nth i vs (W 0))).
    rewrite Load; cbn [option_map]; rewrite W_U; reflexivity.
  - apply Nat.ltb_ge in Small; rewrite nth_overflow by exact Small; reflexivity.
Qed.
Theorem move_operand_reg r o d v : operandValue d o=Some v ->
  Triple [Instruction (Mov64 (Reg r) o)] (fun t=>t=d) (fun t=>RegValue (oneReg r) d t r v).
Proof.
  intros Value p h k t K Code Same N; subst t; eapply ev_instruction; [eapply segment_instruction; exact Code|].
  cbn [interp]; eapply readOp_value; [exact Value|]; rewrite writeReg64; cbn [All].
  replace (Datatypes.S k) with (k+1)%nat by lia; apply N,rv_reg.
Qed.
Lemma result_one_register c d t i v : (i<maxRes)%nat -> RegValue (oneReg (resReg i)) d t (resReg i) v ->
  FullFrame (resultRegisters i 1) (resultMemory c d i 1) d t /\ ResultAt c t i v.
Proof.
  intros Small V; split.
  - apply full_from_register; eapply rf_weaken; [|exact (rv_frame V)].
    intros q Eq; right; exists i; repeat split; try lia; exact Eq.
  - unfold ResultAt; rewrite (proj2 (Nat.ltb_lt i maxRes) Small); exact (rv_value V).
Qed.
Lemma result_one_memory c d t i v A : (maxRes<=i)%nat -> (forall r,A r -> oneReg RCX r) ->
  WordStoreResult A d (resultAddr c d i) v t ->
  FullFrame (resultRegisters i 1) (resultMemory c d i 1) d t /\ ResultAt c t i v.
Proof.
  intros Big Allowed Store; assert (F : FullFrame (resultRegisters i 1) (resultMemory c d i 1) d t).
  { eapply full_weaken; [intros r R; left; apply Allowed,R| |exact (word_store_frame Store)].
    intros q Q; exists i; repeat split; try lia; exact Q. }
  split; [exact F|]; unfold ResultAt; rewrite (proj2 (Nat.ltb_ge i maxRes) Big).
  rewrite (result_addr_frame c _ F (proj2 (result_registers_reserved i 1))),(word_store_memory Store),load_store_word; reflexivity.
Qed.
Theorem loadResultOne_correct c d vs limit i : (i<limit)%nat -> LoadResultsPre c d vs limit ->
  Triple (loadResultOne c (List.length vs) i) (fun t=>t=d)
    (fun t=>FullFrame (resultRegisters i 1) (resultMemory c d i 1) d t /\ ResultAt c t i (nth i vs (W 0))).
Proof.
  intros Bound [Saved Layout]; unfold loadResultOne; destruct (i<?maxRes)%nat eqn:Small.
  - apply Nat.ltb_lt in Small; eapply triple_weaken; [intros t Eq; exact Eq| |apply move_operand_reg,resultSource_value,Saved].
    intros t V; apply result_one_register; [exact Small|exact V].
  - apply Nat.ltb_ge in Small; pose proof (@result_owned c d (List.length vs) limit Layout i ltac:(lia)) as Owned.
    destruct (i<?List.length vs)%nat eqn:Present.
    + assert (Source : operandValue d (RM (Mem (tmp (exprContext c) i)))=Some (nth i vs (W 0))).
      { pose proof (resultSource_value i Saved) as Source; unfold resultSource in Source; rewrite Present in Source; exact Source. }
      change (Triple ([movRM RCX (tmp (exprContext c) i)]++[movMR (slot R15 (tResultOffset (tab c) i)) RCX]) (fun t=>t=d)
        (fun t=>FullFrame (resultRegisters i 1) (resultMemory c d i 1) d t /\ ResultAt c t i (nth i vs (W 0)))).
      eapply triple_bind; [apply move_operand_reg; exact Source|].
      intros ds V; eapply triple_weaken; [intros t Eq; exact Eq| |eapply direct_word_store with (target:=resultAddr c d i) (value:=nth i vs (W 0));
        [|cbn [operandValue]; rewrite (rv_value V); reflexivity|rewrite (rf_memory (rv_frame V)); exact Owned]].
      * intros t Store; eapply result_one_memory with (A:=regUnion (oneReg RCX) (fun _=>False)); [exact Small|intros r [R|Impossible]; [exact R|contradiction]|].
        eapply word_store_after_frame; [exact (rv_frame V)|exact Store].
      * unfold resultAddr; eapply addr_regFrame; [exact (rv_frame V)|split; [unfold oneReg; discriminate|exact I]].
    + apply Nat.ltb_ge in Present; rewrite nth_overflow by exact Present.
      eapply triple_weaken; [intros t Eq; exact Eq| |eapply direct_word_store; [reflexivity|reflexivity|exact Owned]].
      intros t Store; eapply result_one_memory with (A:=fun _=>False); [exact Small|intros r Impossible; contradiction|exact Store].
Qed.
Print Assumptions loadResultOne_correct.
End AguaLLoadResultStep.
