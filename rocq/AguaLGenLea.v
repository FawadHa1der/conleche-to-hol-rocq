(** The three actual genLea optimizations, with wraparound and signed
    immediate conversion proved for arbitrary destination registers. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64CompilerBin X64RegFrame
  AguaL AguaLCompilerLeaf AguaLOperands AguaLLeafObservation AguaLCompileExpr
  AguaLGenPrimitive AguaLGen.
Import ListNotations X64Words X64 X64Parse X64Hoare X64CompilerBin X64RegFrame
  AguaLCompilerLeaf AguaLOperands AguaLLeafObservation AguaLCompileExpr AguaLGenPrimitive AguaLGen.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLGenLea.
Lemma regOf_ready ctx e r d v : regOf ctx e=Some r -> Ready (leafContext ctx) e d v -> regs d r=v.
Proof.
  destruct e; cbn [regOf]; intro H; try discriminate.
  intros [o [O V]]; cbn [leafOperand simpleOp leafContext allocation] in O.
  rewrite H in O; inversion O; subst o; cbn [operandValue] in V; now inversion V.
Qed.
Lemma W_add_W x y : add (W x) (W y)=W (x+y).
Proof.
  unfold add; rewrite !U_W,W_add_mod,Z.add_comm,W_add_mod.
  apply (f_equal W); ring.
Qed.
Lemma slot_word_address d r z : addr d (slot r z)=add (regs d r) (W z).
Proof.
  unfold addr,slot; cbn [base index displacement]; rewrite Z.add_0_r.
  rewrite <-(W_add_W (U (regs d r)) z),W_U; reflexivity.
Qed.
Lemma add_negative a b : add a (sub (W 0) b)=sub a b.
Proof.
  unfold add,sub; rewrite U_W.
  change (W (U a+(-U b) mod wordModulus)=W (U a-U b)).
  rewrite Z.add_comm,W_add_mod; apply (f_equal W); ring.
Qed.
Theorem genLea_correct ctx op a b dst code d va vb :
  genLea ctx op a b dst=Some code ->
  Ready (leafContext ctx) a d va -> Ready (leafContext ctx) b d vb ->
  Triple code (fun t=>t=d) (fun t=>RegValue (oneReg dst) d t dst (evalBin op va vb)).
Proof.
  intros Code RA RB; unfold genLea in Code.
  destruct op; try (destruct (regOf ctx a); destruct b; discriminate).
  - destruct (regOf ctx a) as [r|] eqn:AR; [|destruct b; discriminate].
    pose proof (@regOf_ready ctx a r d va AR RA) as VA.
    destruct b; try discriminate.
    + destruct (fitsImm32 w) eqn:Fit; [|discriminate]. inversion Code; subst code.
      pose proof (@const_ready (leafContext ctx) w d vb RB) as VB; subst vb.
      rewrite <-VA; cbn [evalBin].
      replace (add (regs d r) w) with (addr d (slot r (S w)))
        by (rewrite slot_word_address,word_signed_roundtrip; reflexivity).
      apply lea_reg_correct.
    + destruct (alloc ctx n) as [s|] eqn:BS; [|discriminate]. cbn [option_map] in Code; inversion Code; subst code.
      assert (VB : regs d s=vb) by (eapply (@regOf_ready ctx (AguaL.Var n)); [exact BS|exact RB]).
      cbn [evalBin]; rewrite <-VA,<-VB.
      replace (add (regs d r) (regs d s)) with (addr d (Addr r (Some (s,Sc1)) 0))
        by (unfold addr,add; cbn [base index displacement scaleZ]; apply (f_equal W); ring).
      apply lea_reg_correct.
  - destruct (regOf ctx a) as [r|] eqn:AR; [|destruct b; discriminate].
    pose proof (@regOf_ready ctx a r d va AR RA) as VA.
    destruct b; try discriminate.
    destruct (fitsImm32 (sub (W 0) w)) eqn:Fit; [|discriminate]. inversion Code; subst code.
    pose proof (@const_ready (leafContext ctx) w d vb RB) as VB; subst vb.
    rewrite <-VA; cbn [evalBin].
    replace (sub (regs d r) w) with (addr d (slot r (S (sub (W 0) w))))
      by (rewrite slot_word_address,word_signed_roundtrip,add_negative; reflexivity).
    apply lea_reg_correct.
Qed.
Print Assumptions genLea_correct.
End AguaLGenLea.
