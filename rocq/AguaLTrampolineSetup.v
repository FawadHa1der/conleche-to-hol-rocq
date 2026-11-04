(** Exact register and stack-switch setup after the three pushes. Fuel,
    table pointer and caller stack are saved in their real ABI registers. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Proofs X64Hoare AguaLCompilerLeaf AguaLCompileExpr
  AguaLGenContract AguaLTable AguaLTrampolineRestore.
Import ListNotations X64Words X64 X64Parse X64Layout X64Proofs X64Hoare AguaLCompilerLeaf AguaLCompileExpr
  AguaLGenContract AguaLTable AguaLTrampolineRestore.
Set Implicit Arguments.
Module AguaLTrampolineSetup.
Definition setupCode t := [movRR RBP RSP;movRR R15 RDI;movRR R14 RSI;movRM RSP (slot R15 0);Instruction (Lea RSI (slot R15 (args t)))].
Definition setupState t d top :=
  let d1:=setReg d RBP (regs d RSP) in let d2:=setReg d1 R15 (regs d RDI) in
  let d3:=setReg d2 R14 (regs d RSI) in let d4:=setReg d3 RSP top in
  setReg d4 RSI (addr d4 (slot R15 (args t))).
Lemma move_reg_exact d dst src : Triple [movRR dst src] (fun u=>u=d) (fun u=>u=setReg d dst (regs d src)).
Proof. eapply triple_weaken; [|intros u E; exact E|apply triple_movRR]. intros u ->; reflexivity. Qed.
Lemma lea_exact d dst a : Triple [Instruction (Lea dst a)] (fun u=>u=d) (fun u=>u=setReg d dst (addr d a)).
Proof.
  intros p h k u K Code Same Next; subst u; eapply ev_lea; [eapply segment_instruction,Code|].
  replace (Datatypes.S k) with (k+1)%nat by lia; apply Next; reflexivity.
Qed.
Theorem setup_correct t d top : load 8 (dmem d) (regs d RDI)=Some (U top) ->
  Triple (setupCode t) (fun u=>u=d) (fun u=>u=setupState t d top).
Proof.
  intro Top; unfold setupCode.
  change (Triple ([movRR RBP RSP]++[movRR R15 RDI;movRR R14 RSI;movRM RSP (slot R15 0);Instruction (Lea RSI (slot R15 (args t)))])
    (fun u=>u=d) (fun u=>u=setupState t d top)).
  eapply triple_bind; [apply move_reg_exact|]. intros u ->.
  change (Triple ([movRR R15 RDI]++[movRR R14 RSI;movRM RSP (slot R15 0);Instruction (Lea RSI (slot R15 (args t)))])
    (fun u=>u=setReg d RBP (regs d RSP)) (fun u=>u=setupState t d top)).
  eapply triple_bind; [apply move_reg_exact|]. intros u ->.
  change (Triple ([movRR R14 RSI]++[movRM RSP (slot R15 0);Instruction (Lea RSI (slot R15 (args t)))])
    (fun u=>u=setReg (setReg d RBP (regs d RSP)) R15 (regs d RDI)) (fun u=>u=setupState t d top)).
  eapply triple_bind; [apply move_reg_exact|]. intros u ->.
  change (Triple ([movRM RSP (slot R15 0)]++[Instruction (Lea RSI (slot R15 (args t)))])
    (fun u=>u=setReg (setReg (setReg d RBP (regs d RSP)) R15 (regs d RDI)) R14 (regs d RSI)) (fun u=>u=setupState t d top)).
  eapply triple_bind; [apply move_memory_exact with (v:=top)|].
  - change (load 8 (dmem d) (W (U (regs d RDI)+0+0))=Some (U top)); rewrite !Z.add_0_r,W_U; exact Top.
  - intros u ->; apply lea_exact.
Qed.
Theorem setup_values t d top :
  let u:=setupState t d top in dmem u=dmem d /\ regs u RBP=regs d RSP /\ regs u R15=regs d RDI /\
  regs u R14=regs d RSI /\ regs u RSP=top /\ regs u RSI=W (U (regs d RDI)+args t).
Proof. repeat split; try reflexivity; change (W (U (regs d RDI)+args t+0)=W (U (regs d RDI)+args t)); rewrite Z.add_0_r; reflexivity. Qed.
Print Assumptions setup_correct.
End AguaLTrampolineSetup.
