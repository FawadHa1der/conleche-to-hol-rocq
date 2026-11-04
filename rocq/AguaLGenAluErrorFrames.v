(** Error correspondence for all optimized ALU selectors. Any operand omitted
    by an in-place optimization is a proved total source leaf. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import X64Words X64 X64Parse X64CompilerBin X64RegisterExit
  AguaL AguaLOperands AguaLTemps AguaLCompileExpr AguaLScalar AguaLExprFacts AguaLGenPrimitive AguaLGen
  AguaLGenContract AguaLGenAlu AguaLGenFramedErrorContract AguaLGenErrorFrameCompose.
Import ListNotations X64Words X64 X64Parse X64CompilerBin X64RegisterExit AguaLOperands
  AguaLTemps AguaLCompileExpr AguaLScalar AguaLExprFacts AguaLGenPrimitive AguaLGen
  AguaLGenContract AguaLGenAlu AguaLGenFramedErrorContract AguaLGenErrorFrameCompose.
Set Implicit Arguments.
Module AguaLGenAluErrorFrames.
Theorem genAlu_error c w l op a b : FramedErrorCorrect c w l a -> FramedErrorCorrect c w l b ->
  forall dst fr d code, (Fails a l \/ Fails b l) ->
  genAlu (core c) op a b (gen c a) (gen c b) dst fr=Some code ->
  Pre c w l d (AguaL.Binary op a b) dst fr -> Layouts (core c) a -> Layouts (core c) b -> Analysis c l ->
  RegExits code "ca_error"%string (allowed dst fr) d.
Proof.
  intros IHA IHB dst fr d code Failure Code P LA LB Analysis.
  destruct (pre_source P) as [FA FB]; destruct (pre_registers P) as [SA SB].
  unfold genAlu in Code; destruct (genLea (core c) op a b dst) as [lc|] eqn:Lea.
  - destruct (@genLea_simple (core c) op a b dst lc Lea) as [A B]; exfalso;
      destruct Failure as [H|H]; [exact (@simple_not_fails a l A H)|exact (@simple_not_fails b l B H)].
  - destruct (simpleOp (leafContext (core c)) b) as [ob|] eqn:OB.
    + assert (BadA : Fails a l).
      { destruct Failure as [H|H]; [exact H|exfalso; eapply simple_not_fails; [eapply simpleOp_simple; exact OB|exact H]]. }
      destruct (gen c a dst fr) as [ca|] eqn:GA; [|discriminate].
      destruct (aluOp op dst ob) as [instr|]; [|discriminate].
      cbn [obind option_map] in Code; inversion Code; subst code.
      eapply generated_error_suffix; [exact IHA|exact BadA|exact GA|exact P|exact FA|exact SA|exact LA|exact Analysis].
    + destruct (if comm op then simpleOp (leafContext (core c)) a else None) as [oa|] eqn:OA.
      * assert (Comm : comm op=true) by (destruct (comm op); [reflexivity|discriminate]); rewrite Comm in OA.
        assert (BadB : Fails b l).
        { destruct Failure as [H|H]; [exfalso; eapply simple_not_fails; [eapply simpleOp_simple; exact OA|exact H]|exact H]. }
        destruct (gen c b dst fr) as [cb|] eqn:GB; [|discriminate].
        destruct (aluOp op dst oa) as [instr|]; [|discriminate].
        cbn [obind option_map] in Code; inversion Code; subst code.
        eapply generated_error_suffix; [exact IHB|exact BadB|exact GB|exact P|exact FB|exact SB|exact LB|exact Analysis].
      * destruct fr as [|tmp rest]; [discriminate|].
        destruct (gen c a dst (tmp::rest)) as [ca|] eqn:GA; [|discriminate].
        destruct (gen c b tmp rest) as [cb|] eqn:GB; [|discriminate].
        destruct (aluOp op dst (RM (Reg tmp))) as [instr|]; [|discriminate].
        cbn [obind option_map] in Code; inversion Code; subst code.
        eapply generated_pair_error; [exact IHA|exact IHB|exact Failure|exact GA|exact GB|exact P|
          exact FA|exact FB|exact SA|exact SB|exact LA|exact LB|exact Analysis|exact (pre_distinct P)| |auto|].
        -- pose proof (pre_distinct P) as ND; inversion ND; assumption.
        -- unfold allowed; cbn [In]; auto.
Qed.
Print Assumptions genAlu_error.
End AguaLGenAluErrorFrames.
