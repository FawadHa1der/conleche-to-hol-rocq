(** The complete concrete ca_finish epilogue: recover the external stack,
    pop the table pointer, restore four table-saved registers, pop R14/RBP
    and return to the original stack word. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Layout X64Proofs X64Hoare X64ReturnHoare X64StackHoare
  AguaLCompilerLeaf AguaLCompileExpr AguaLCompileProgram AguaLTrampolineRestore.
Import ListNotations X64Words X64 X64Parse X64Layout X64Proofs X64Hoare X64ReturnHoare X64StackHoare
  AguaLCompilerLeaf AguaLCompileExpr AguaLCompileProgram AguaLTrampolineRestore.
Set Implicit Arguments.
Module AguaLTrampolineFinish.
Definition finishCode t np := [movRR RSP RBP;Instruction (Pop (Reg R15))]++restoreSaved t np++
  [Instruction (Pop (Reg R14));Instruction (Pop (Reg RBP));Instruction Ret].
Definition finishStack d := setReg d RSP (regs d RBP).
Definition finishTable d pointer := popState (finishStack d) R15 pointer.
Definition finishRestored d pointer v15 vbx v12 v13 := restoredState (finishTable d pointer) v15 vbx v12 v13.
Definition finishPopped d pointer v15 vbx v12 v13 v14 vbp :=
  popState (popState (finishRestored d pointer v15 vbx v12 v13) R14 v14) RBP vbp.
Definition finishState d pointer v15 vbx v12 v13 v14 vbp :=
  let u:=finishPopped d pointer v15 vbx v12 v13 v14 vbp in setReg u RSP (add (regs u RSP) (W 8)).
Lemma return_exact d target : load 8 (dmem d) (regs d RSP)=Some (U target) ->
  ReturnTriple [Instruction Ret] target (fun u=>u=d) (fun u=>u=setReg d RSP (add (regs d RSP) (W 8))).
Proof.
  intros Read p h k u K Code Same Next; subst u; eapply ev_ret;
    [eapply segment_instruction; exact Code|exact Read|]. rewrite W_U; apply Next; reflexivity.
Qed.
Theorem finish_correct t np d pointer v15 vbx v12 v13 v14 vbp target :
  load 8 (dmem d) (regs d RBP)=Some (U pointer) ->
  load 8 (dmem d) (add (regs d RBP) (W 8))=Some (U v14) ->
  load 8 (dmem d) (add (add (regs d RBP) (W 8)) (W 8))=Some (U vbp) ->
  load 8 (dmem d) (add (add (add (regs d RBP) (W 8)) (W 8)) (W 8))=Some (U target) ->
  load 8 (dmem d) (addr (finishTable d pointer) (slot R15 (saveOffset t np)))=Some (U v15) ->
  load 8 (dmem d) (addr (finishTable d pointer) (slot R15 (saveOffset t np+8)))=Some (U vbx) ->
  load 8 (dmem d) (addr (finishTable d pointer) (slot R15 (saveOffset t np+16)))=Some (U v12) ->
  load 8 (dmem d) (addr (finishTable d pointer) (slot R15 (saveOffset t np+24)))=Some (U v13) ->
  ReturnTriple (finishCode t np) target (fun u=>u=d)
    (fun u=>u=finishState d pointer v15 vbx v12 v13 v14 vbp).
Proof.
  intros Pointer V14 VBP Target V15 VBX V12 V13; unfold finishCode.
  change (ReturnTriple ([movRR RSP RBP]++([Instruction (Pop (Reg R15))]++restoreSaved t np++
    [Instruction (Pop (Reg R14));Instruction (Pop (Reg RBP));Instruction Ret])) target
    (fun u=>u=d) (fun u=>u=finishState d pointer v15 vbx v12 v13 v14 vbp)).
  eapply return_prefix_bind with (Q:=fun u=>u=finishStack d).
  - eapply triple_weaken; [|intros u E; exact E|apply triple_movRR]. intros u ->; reflexivity.
  - intros u ->; eapply return_prefix_bind; [apply pop_instruction; exact Pointer|]. intros u ->.
    eapply return_prefix_bind; [apply restore_saved_correct; [exact V15|exact VBX|exact V12|exact V13]|]. intros u ->.
    change (ReturnTriple ([Instruction (Pop (Reg R14))]++[Instruction (Pop (Reg RBP));Instruction Ret]) target
      (fun u=>u=finishRestored d pointer v15 vbx v12 v13) (fun u=>u=finishState d pointer v15 vbx v12 v13 v14 vbp)).
    eapply return_prefix_bind; [apply pop_instruction; exact V14|]. intros u ->.
    change (ReturnTriple ([Instruction (Pop (Reg RBP))]++[Instruction Ret]) target
      (fun u=>u=popState (finishRestored d pointer v15 vbx v12 v13) R14 v14)
      (fun u=>u=finishState d pointer v15 vbx v12 v13 v14 vbp)).
    eapply return_prefix_bind; [apply pop_instruction; exact VBP|]. intros u ->.
    apply return_exact; exact Target.
Qed.
Theorem finish_values d pointer v15 vbx v12 v13 v14 vbp :
  let u:=finishState d pointer v15 vbx v12 v13 v14 vbp in
  dmem u=dmem d /\ regs u R15=v15 /\ regs u RBX=vbx /\ regs u R12=v12 /\ regs u R13=v13 /\
  regs u R14=v14 /\ regs u RBP=vbp /\ regs u RAX=regs d RAX /\ regs u RDX=regs d RDX /\
  regs u RSP=add (add (add (add (regs d RBP) (W 8)) (W 8)) (W 8)) (W 8).
Proof. repeat split; reflexivity. Qed.
Print Assumptions finish_correct.
Print Assumptions finish_values.
End AguaLTrampolineFinish.
