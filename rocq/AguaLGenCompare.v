(** All genCmp paths, proved directly for concrete comparison flags. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64CompilerBin X64RegFrame
  AguaL AguaLOperands AguaLLeafObservation AguaLTemps AguaLCompileExpr AguaLCompilerCmp
  AguaLCompilerCompare AguaLScalar AguaLExprFacts AguaLExprBinary AguaLGen AguaLGenObserve AguaLGenContract.
Import ListNotations X64Words X64 X64Parse X64Hoare X64CompilerBin X64RegFrame
  AguaLOperands AguaLLeafObservation AguaLTemps AguaLCompileExpr AguaLCompilerCmp
  AguaLCompilerCompare AguaLScalar AguaLExprFacts AguaLExprBinary AguaLGen AguaLGenObserve AguaLGenContract.
Set Implicit Arguments.
Module AguaLGenCompare.
Definition FlagsFrame A d t cc value := RegFrame A d t /\ test cc (status t)=value.
Lemma cmp_flags_correct A cc m o d va vb value :
  operandValue d (RM m)=Some va -> operandValue d o=Some vb ->
  test cc (subFlags va vb (sub va vb))=value ->
  Triple [Instruction (Cmp m o)] (fun t=>t=d) (fun t=>FlagsFrame A d t cc value).
Proof.
  intros L R V; eapply triple_weaken with (Q:=fun t=>t=setFlags d (subFlags va vb (sub va vb)));
    [intros t E; exact E| |eapply cmp_operand_correct; eauto].
  intros t E; subst t; split; [apply rf_flags|exact V].
Qed.
Theorem cmpIn_flags_correct A ctx c a b cc i d va vb :
  cmpIn ctx c a b=Some (cc,i) -> Ready (leafContext ctx) a d va -> Ready (leafContext ctx) b d vb ->
  Triple [i] (fun t=>t=d) (fun t=>FlagsFrame A d t cc (AguaL.evalCmp c va vb)).
Proof.
  unfold cmpIn; intros C RA RB.
  destruct (simpleOp (leafContext ctx) a) as [oa|] eqn:SA; [|discriminate].
  destruct (simpleOp (leafContext ctx) b) as [ob|] eqn:SB; [|destruct oa; discriminate].
  pose proof (@simpleOp_ready _ _ _ _ _ RA SA) as VA.
  pose proof (@simpleOp_ready _ _ _ _ _ RB SB) as VB.
  destruct oa as [ma|za].
  - destruct (cmpOk ma ob); [|discriminate]. inversion C; subst cc i.
    eapply cmp_flags_correct; [exact VA|exact VB|apply cmpCC_correct].
  - destruct ob as [mb|zb]; [|discriminate].
    destruct (cmpOk mb (Imm za)); [|discriminate]. inversion C; subst cc i.
    eapply cmp_flags_correct; [exact VB|exact VA|apply swapCC_correct].
Qed.
Theorem genCmp_correct c w l op a b : Correct c w l a -> Correct c w l b ->
  forall dst fr d va vb cc code,
  AguaL.evalE a l=AguaL.Ok va -> AguaL.evalE b l=AguaL.Ok vb ->
  genCmp (core c) op a b (gen c a) (gen c b) (dst::fr)=Some (cc,code) ->
  Pre c w l d (AguaL.CmpW op a b) dst fr ->
  Triple code (fun t=>t=d) (fun t=>FlagsFrame (allowed dst fr) d t cc (AguaL.evalCmp op va vb)).
Proof.
  intros IHA IHB dst fr d va vb cc code EA EB Code P.
  destruct (pre_source P) as [FA FB]; destruct (pre_registers P) as [SA SB].
  unfold genCmp in Code; destruct (cmpIn (core c) op a b) as [[c0 instr]|] eqn:InPlace.
  - inversion Code; subst cc code. destruct (@cmpIn_simple (core c) op a b c0 instr InPlace) as [SimpleA SimpleB].
    eapply cmpIn_flags_correct; [exact InPlace|eapply facts_simple; eauto|eapply facts_simple; eauto].
  - destruct (simpleOp (leafContext (core c)) b) as [ob|] eqn:OB.
    + destruct (gen c a dst fr) as [ca|] eqn:GA; [|discriminate].
      cbn [option_map] in Code; inversion Code; subst cc code.
      pose proof (IHA dst fr d va ca GA EA (pre_initial_child a P FA SA)) as A.
      eapply triple_bind; [exact A|]; intros da VA.
      assert (ReadyB : Ready (leafContext (core c)) b da vb).
      { eapply facts_simple; [eapply facts_regFrame;
          [exact (rv_frame VA)|exact (pre_table_reg P)|exact SB|exact FB]|eapply simpleOp_simple; exact OB|exact EB]. }
      eapply triple_weaken; [intros t E; exact E| |eapply cmp_flags_correct with (A:=allowed dst fr);
        [|eapply simpleOp_ready; eauto|apply cmpCC_correct]].
      * intros out [F Value]; split; [eapply frame_continue; [exact (rv_frame VA)|exact F|auto]|exact Value].
      * cbn [operandValue]; rewrite (rv_value VA); reflexivity.
    + destruct (simpleOp (leafContext (core c)) a) as [oa|] eqn:OA.
      * destruct (gen c b dst fr) as [cb|] eqn:GB; [|discriminate].
        cbn [option_map] in Code; inversion Code; subst cc code.
        pose proof (IHB dst fr d vb cb GB EB (pre_initial_child b P FB SB)) as B.
        eapply triple_bind; [exact B|]; intros db VB.
        assert (ReadyA : Ready (leafContext (core c)) a db va).
        { eapply facts_simple; [eapply facts_regFrame;
            [exact (rv_frame VB)|exact (pre_table_reg P)|exact SA|exact FA]|eapply simpleOp_simple; exact OA|exact EA]. }
        eapply triple_weaken; [intros t E; exact E| |eapply cmp_flags_correct with (A:=allowed dst fr);
          [|eapply simpleOp_ready; eauto|apply swapCC_correct]].
        -- intros out [F Value]; split; [eapply frame_continue; [exact (rv_frame VB)|exact F|auto]|exact Value].
        -- cbn [operandValue]; rewrite (rv_value VB); reflexivity.
      * destruct fr as [|tmp rest]; [discriminate|].
        destruct (gen c a dst (tmp::rest)) as [ca|] eqn:GA; [|discriminate].
        destruct (gen c b tmp rest) as [cb|] eqn:GB; [|discriminate].
        cbn [obind option_map] in Code; inversion Code; subst cc code.
        assert (Sub : forall r,allowed tmp rest r -> allowed dst (tmp::rest) r) by (unfold allowed; simpl; auto).
        pose proof (pre_distinct P) as ND; inversion ND as [|? ? NotDst NDrest]; subst.
        pose proof (IHA dst (tmp::rest) d va ca GA EA (pre_initial_child a P FA SA)) as A.
        eapply triple_bind; [exact A|]; intros da VA.
        assert (PB : Pre c w l da b tmp rest).
        { eapply pre_child; [exact P|exact NDrest|exact Sub|exact FB|exact SB|exact (rv_frame VA)]. }
        pose proof (IHB tmp rest da vb cb GB EB PB) as B.
        eapply triple_bind; [exact B|]; intros db VB.
        assert (Dest : regs db dst=va) by (rewrite (rf_regs (rv_frame VB) dst NotDst); exact (rv_value VA)).
        eapply triple_weaken; [intros t E; exact E| |eapply cmp_flags_correct with (A:=allowed dst (tmp::rest));
          [| |apply cmpCC_correct]].
        -- intros out [F Value]; split.
           ++ eapply frame_continue; [eapply frame_continue; [exact (rv_frame VA)|exact (rv_frame VB)|exact Sub]|exact F|auto].
           ++ exact Value.
        -- cbn [operandValue]; rewrite Dest; reflexivity.
        -- cbn [operandValue]; rewrite (rv_value VB); reflexivity.
Qed.
Print Assumptions genCmp_correct.
End AguaLGenCompare.
