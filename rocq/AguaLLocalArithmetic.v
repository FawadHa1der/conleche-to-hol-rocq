(** Arithmetic updates of local destinations, with the register/memory
    selector used by genInPlace. Both cases produce the same source value. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Hoare X64CompilerBin X64RegFrame
  AguaL AguaLCompilerLeaf AguaLOperands AguaLLeafObservation AguaLCompileExpr AguaLExprFacts
  AguaLCompilerDirect AguaLGenPrimitive AguaLCompileContext AguaLLocalTarget AguaLMemoryAlu.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Hoare X64CompilerBin X64RegFrame
  AguaLCompilerLeaf AguaLOperands AguaLLeafObservation AguaLCompileExpr AguaLExprFacts
  AguaLCompilerDirect AguaLGenPrimitive AguaLCompileContext AguaLLocalTarget AguaLMemoryAlu.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLLocalArithmetic.
Lemma operand_word_read d a v : operandValue d (RM (Mem a))=Some v -> load 8 (dmem d) (addr d a)=Some (U v).
Proof.
  unfold operandValue; destruct (load 8 (dmem d) (addr d a)) as [z|] eqn:Load; [|discriminate].
  cbn [option_map]; intro Value; inversion Value; subst v.
  pose proof (@load_range 8 (dmem d) (addr d a) z Load) as Range.
  change (0<=z<wordModulus) in Range; rewrite U_W,Z.mod_small by exact Range; reflexivity.
Qed.
Lemma facts_local_value c w l d x : Facts (exprContext c) w l d (AguaL.Var x) -> localValue c x d (AguaL.locals l x).
Proof.
  intros Facts; destruct (Facts (AguaL.locals l x) eq_refl) as [o [Op Value]].
  unfold localValue,localRM; cbn [leafOperand simpleOp leafContext exprContext AguaLCompileExpr.alloc AguaLCompilerLeaf.allocation] in Op.
  inversion Op; subst o; exact Value.
Qed.
Definition localAlu c x op o := match lookupAlloc x (allocation c) with
  | Some r=>aluOp op r o|None=>aluDirect op (Mem (localSlot x)) o end.
Theorem localAlu_correct c x op o instr d left right : localAlu c x op o=Some instr ->
  localValue c x d left -> operandValue d o=Some right ->
  Triple [Instruction instr] (fun t=>t=d) (fun t=>LocalStoreResult c x d (evalBin op left right) t).
Proof.
  intros Code Left Right; unfold localAlu,localValue,localRM in *; destruct (lookupAlloc x (allocation c)) as [r|] eqn:Alloc.
  - cbn [operandValue] in Left; inversion Left.
    eapply triple_weaken; [intros t Eq; exact Eq| |eapply aluOp_correct; [exact Code|exact Right]].
    intros t V; apply local_register_result with (r:=r); [exact Alloc|exact V].
  - eapply triple_weaken; [intros t Eq; exact Eq| |eapply aluDirect_memory_correct;
      [exact Code|apply operand_word_read; exact Left|exact Right]].
    intros t Store; apply local_memory_result; [exact Alloc|exact Store].
Qed.
Print Assumptions localAlu_correct.
End AguaLLocalArithmetic.
