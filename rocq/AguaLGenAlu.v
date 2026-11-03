(** All paths of the optimized two-operand generator: LEA folding,
    right/left operand in place, and recursively allocated scratch register. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64CompilerBin X64RegFrame
  AguaL AguaLOperands AguaLLeafObservation AguaLTemps AguaLCompileExpr AguaLScalar
  AguaLExprFacts AguaLExprBinary AguaLGenPrimitive AguaLGen AguaLGenObserve AguaLGenLea AguaLGenContract.
Import ListNotations X64Words X64 X64Parse X64Hoare X64CompilerBin X64RegFrame
  AguaLOperands AguaLLeafObservation AguaLTemps AguaLCompileExpr AguaLScalar
  AguaLExprFacts AguaLExprBinary AguaLGenPrimitive AguaLGen AguaLGenObserve AguaLGenLea AguaLGenContract.
Set Implicit Arguments.
Module AguaLGenAlu.
Lemma regOf_simple ctx a r : regOf ctx a=Some r -> isSimple a=true.
Proof. destruct a; cbn [regOf isSimple]; intro H; try discriminate; reflexivity. Qed.
Lemma genLea_simple ctx op a b dst code : genLea ctx op a b dst=Some code -> isSimple a=true /\ isSimple b=true.
Proof.
  intro C; destruct op,b; cbn [genLea] in C; try discriminate;
    destruct (regOf ctx a) eqn:A; try discriminate.
  all: split; [eapply regOf_simple; exact A|reflexivity].
Qed.
Lemma evalBin_comm op a b : comm op=true -> evalBin op a b=evalBin op b a.
Proof.
  destruct op; cbn [comm evalBin]; intro H; try discriminate;
    try apply add_comm; try (unfold mul; now rewrite Z.mul_comm);
    apply (f_equal W); auto using Z.land_comm,Z.lor_comm,Z.lxor_comm.
Qed.
Theorem genAlu_correct c w l op a b : Correct c w l a -> Correct c w l b ->
  forall dst fr d va vb code,
  AguaL.evalE a l=AguaL.Ok va -> AguaL.evalE b l=AguaL.Ok vb ->
  genAlu (core c) op a b (gen c a) (gen c b) dst fr=Some code ->
  Pre c w l d (AguaL.Binary op a b) dst fr ->
  Triple code (fun t=>t=d) (fun t=>RegValue (allowed dst fr) d t dst (evalBin op va vb)).
Proof.
  intros IHA IHB dst fr d va vb code EA EB Code P.
  destruct (pre_source P) as [FA FB]; destruct (pre_registers P) as [SA SB].
  unfold genAlu in Code; destruct (genLea (core c) op a b dst) as [lc|] eqn:Lea.
  - inversion Code; subst code. destruct (@genLea_simple (core c) op a b dst lc Lea) as [SimpleA SimpleB].
    eapply triple_weaken; [intros t E; exact E| |eapply genLea_correct;
      [exact Lea|eapply facts_simple; eauto|eapply facts_simple; eauto]].
    intros t R; eapply rv_weaken; [apply one_allowed|exact R].
  - destruct (simpleOp (leafContext (core c)) b) as [ob|] eqn:OB.
    + destruct (gen c a dst fr) as [ca|] eqn:GA; [|discriminate].
      destruct (aluOp op dst ob) as [instr|] eqn:Op; [|discriminate].
      cbn [obind option_map] in Code; inversion Code; subst code.
      pose proof (IHA dst fr d va ca GA EA (pre_initial_child a P FA SA)) as A.
      eapply triple_bind; [exact A|]; intros da VA.
      assert (ReadyB : Ready (leafContext (core c)) b da vb).
      { eapply facts_simple; [eapply facts_regFrame;
          [exact (rv_frame VA)|exact (pre_table_reg P)|exact SB|exact FB]|eapply simpleOp_simple; exact OB|exact EB]. }
      eapply triple_weaken; [intros t E; exact E| |eapply aluOp_correct; [exact Op|eapply simpleOp_ready; eauto]].
      intros out V; constructor.
      * eapply frame_continue; [exact (rv_frame VA)|exact (rv_frame V)|apply one_allowed].
      * rewrite <-(rv_value VA); exact (rv_value V).
    + destruct (if comm op then simpleOp (leafContext (core c)) a else None) as [oa|] eqn:OA.
      * assert (Comm : comm op=true) by (destruct (comm op); [reflexivity|discriminate]).
        rewrite Comm in OA.
        destruct (gen c b dst fr) as [cb|] eqn:GB; [|discriminate].
        destruct (aluOp op dst oa) as [instr|] eqn:Op; [|discriminate].
        cbn [obind option_map] in Code; inversion Code; subst code.
        pose proof (IHB dst fr d vb cb GB EB (pre_initial_child b P FB SB)) as B.
        eapply triple_bind; [exact B|]; intros db VB.
        assert (ReadyA : Ready (leafContext (core c)) a db va).
        { eapply facts_simple; [eapply facts_regFrame;
            [exact (rv_frame VB)|exact (pre_table_reg P)|exact SA|exact FA]|eapply simpleOp_simple; exact OA|exact EA]. }
        eapply triple_weaken; [intros t E; exact E| |eapply aluOp_correct; [exact Op|eapply simpleOp_ready; eauto]].
        intros out V; constructor.
        -- eapply frame_continue; [exact (rv_frame VB)|exact (rv_frame V)|apply one_allowed].
        -- rewrite (evalBin_comm op va vb Comm),<-(rv_value VB); exact (rv_value V).
      * destruct fr as [|tmp rest]; [discriminate|].
        destruct (gen c a dst (tmp::rest)) as [ca|] eqn:GA; [|discriminate].
        destruct (gen c b tmp rest) as [cb|] eqn:GB; [|discriminate].
        destruct (aluOp op dst (RM (Reg tmp))) as [instr|] eqn:Op; [|discriminate].
        cbn [obind option_map] in Code; inversion Code; subst code.
        assert (Sub : forall r,allowed tmp rest r -> allowed dst (tmp::rest) r) by (unfold allowed; simpl; auto).
        pose proof (pre_distinct P) as ND; inversion ND as [|? ? NotDst NDrest]; subst.
        pose proof (IHA dst (tmp::rest) d va ca GA EA (pre_initial_child a P FA SA)) as A.
        eapply triple_bind; [exact A|]; intros da VA.
        assert (PB : Pre c w l da b tmp rest).
        { eapply pre_child; [exact P|exact NDrest|exact Sub|exact FB|exact SB|exact (rv_frame VA)]. }
        pose proof (IHB tmp rest da vb cb GB EB PB) as B.
        eapply triple_bind; [exact B|]; intros db VB.
        assert (Dest : regs db dst=va).
        { rewrite (rf_regs (rv_frame VB) dst NotDst); exact (rv_value VA). }
        eapply triple_weaken; [intros t E; exact E| |eapply aluOp_correct; [exact Op|]].
        -- intros out V; constructor.
           ++ eapply frame_continue; [eapply frame_continue; [exact (rv_frame VA)|exact (rv_frame VB)|exact Sub]|exact (rv_frame V)|apply one_allowed].
           ++ rewrite <-Dest; exact (rv_value V).
        -- cbn [operandValue]; rewrite (rv_value VB); reflexivity.
Qed.
Print Assumptions genAlu_correct.
End AguaLGenAlu.
