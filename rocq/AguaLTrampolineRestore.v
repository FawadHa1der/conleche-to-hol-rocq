(** Exact restoration of the four table-saved callee registers. R15 is
    restored last, so every preceding load uses the live table pointer. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64RegFrame AguaLCompilerLeaf AguaLCompileExpr
  AguaLGenObserve AguaLGenContract AguaLCompileProgram.
Import ListNotations X64Words X64 X64Parse X64Hoare X64RegFrame AguaLCompilerLeaf AguaLCompileExpr
  AguaLGenObserve AguaLGenContract AguaLCompileProgram.
Set Implicit Arguments.
Module AguaLTrampolineRestore.
Definition restoreSaved t np := [movRM RBX (slot R15 (saveOffset t np+8));movRM R12 (slot R15 (saveOffset t np+16));
  movRM R13 (slot R15 (saveOffset t np+24));movRM R15 (slot R15 (saveOffset t np))].
Definition restoredState d v15 vbx v12 v13 := setReg (setReg (setReg (setReg d RBX vbx) R12 v12) R13 v13) R15 v15.
Lemma move_memory_exact d r a v : load 8 (dmem d) (addr d a)=Some (U v) ->
  Triple [movRM r a] (fun u=>u=d) (fun u=>u=setReg d r v).
Proof.
  intro Read; eapply triple_weaken; [|intros u E; exact E|apply triple_movRM with (v:=U v)].
  intros u ->; split; [exact Read|rewrite W_U; reflexivity].
Qed.
Lemma table_load_set d r v off : r<>R15 ->
  load 8 (dmem (setReg d r v)) (addr (setReg d r v) (slot R15 off))=load 8 (dmem d) (addr d (slot R15 off)).
Proof.
  intro Other; rewrite (rf_memory (rf_reg d r v)),(addr_regFrame (rf_reg d r v)); [reflexivity|].
  split; [intro Eq; apply Other; symmetry; exact Eq|exact I].
Qed.
Theorem restore_saved_correct t np d v15 vbx v12 v13 :
  load 8 (dmem d) (addr d (slot R15 (saveOffset t np)))=Some (U v15) ->
  load 8 (dmem d) (addr d (slot R15 (saveOffset t np+8)))=Some (U vbx) ->
  load 8 (dmem d) (addr d (slot R15 (saveOffset t np+16)))=Some (U v12) ->
  load 8 (dmem d) (addr d (slot R15 (saveOffset t np+24)))=Some (U v13) ->
  Triple (restoreSaved t np) (fun u=>u=d) (fun u=>u=restoredState d v15 vbx v12 v13).
Proof.
  intros V15 VBX V12 V13; unfold restoreSaved.
  change (Triple ([movRM RBX (slot R15 (saveOffset t np+8))]++
    [movRM R12 (slot R15 (saveOffset t np+16));movRM R13 (slot R15 (saveOffset t np+24));movRM R15 (slot R15 (saveOffset t np))])
    (fun u=>u=d) (fun u=>u=restoredState d v15 vbx v12 v13)).
  eapply triple_bind; [apply move_memory_exact,VBX|]. intros u ->.
  change (Triple ([movRM R12 (slot R15 (saveOffset t np+16))]++
    [movRM R13 (slot R15 (saveOffset t np+24));movRM R15 (slot R15 (saveOffset t np))])
    (fun u=>u=setReg d RBX vbx) (fun u=>u=restoredState d v15 vbx v12 v13)).
  eapply triple_bind; [apply move_memory_exact; rewrite table_load_set by discriminate; exact V12|]. intros u ->.
  change (Triple ([movRM R13 (slot R15 (saveOffset t np+24))]++[movRM R15 (slot R15 (saveOffset t np))])
    (fun u=>u=setReg (setReg d RBX vbx) R12 v12) (fun u=>u=restoredState d v15 vbx v12 v13)).
  eapply triple_bind; [apply move_memory_exact; rewrite !table_load_set by discriminate; exact V13|]. intros u ->.
  apply move_memory_exact; rewrite !table_load_set by discriminate; exact V15.
Qed.
Lemma restored_memory d v15 vbx v12 v13 : dmem (restoredState d v15 vbx v12 v13)=dmem d.
Proof. reflexivity. Qed.
Lemma restored_register d v15 vbx v12 v13 r : r<>R15 -> r<>R13 -> r<>R12 -> r<>RBX ->
  regs (restoredState d v15 vbx v12 v13) r=regs d r.
Proof. intros; unfold restoredState; cbn [setReg regs]; rewrite !putReg_other by assumption; reflexivity. Qed.
Lemma restored_values d v15 vbx v12 v13 :
  regs (restoredState d v15 vbx v12 v13) R15=v15 /\ regs (restoredState d v15 vbx v12 v13) RBX=vbx /\
  regs (restoredState d v15 vbx v12 v13) R12=v12 /\ regs (restoredState d v15 vbx v12 v13) R13=v13.
Proof. repeat split; reflexivity. Qed.
Print Assumptions restore_saved_correct.
End AguaLTrampolineRestore.
