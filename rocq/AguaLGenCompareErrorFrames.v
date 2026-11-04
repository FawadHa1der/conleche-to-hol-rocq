(** All comparison-generator failure paths, including reversed operands and
    recursively allocated children. A direct compare has total source leaves. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import X64Words X64 X64Parse X64RegisterExit AguaL AguaLOperands
  AguaLCompileExpr AguaLScalar AguaLExprFacts AguaLGen AguaLGenContract
  AguaLGenFramedErrorContract AguaLGenErrorFrameCompose.
Import ListNotations X64Words X64 X64Parse X64RegisterExit AguaLOperands AguaLCompileExpr
  AguaLScalar AguaLExprFacts AguaLGen AguaLGenContract AguaLGenFramedErrorContract AguaLGenErrorFrameCompose.
Set Implicit Arguments.
Module AguaLGenCompareErrorFrames.
Theorem genCmp_error c w l op a b : FramedErrorCorrect c w l a -> FramedErrorCorrect c w l b ->
  forall dst fr d cc code,(Fails a l \/ Fails b l) ->
  genCmp (core c) op a b (gen c a) (gen c b) (dst::fr)=Some (cc,code) ->
  Pre c w l d (AguaL.CmpW op a b) dst fr -> Layouts (core c) a -> Layouts (core c) b -> Analysis c l ->
  RegExits code "ca_error"%string (allowed dst fr) d.
Proof.
  intros IHA IHB dst fr d cc code Failure Code P LA LB Analysis.
  destruct (pre_source P) as [FA FB]; destruct (pre_registers P) as [SA SB].
  unfold genCmp in Code; destruct (cmpIn (core c) op a b) as [[cc0 instr]|] eqn:C.
  - destruct (@cmpIn_simple (core c) op a b cc0 instr C) as [A B]; exfalso;
      destruct Failure as [H|H]; [exact (@simple_not_fails a l A H)|exact (@simple_not_fails b l B H)].
  - destruct (simpleOp (leafContext (core c)) b) as [ob|] eqn:OB.
    + assert (BadA : Fails a l).
      { destruct Failure as [H|H]; [exact H|exfalso; eapply simple_not_fails; [eapply simpleOp_simple; exact OB|exact H]]. }
      destruct (gen c a dst fr) as [ca|] eqn:GA; [|discriminate].
      cbn [option_map] in Code; inversion Code; subst cc code.
      eapply generated_error_suffix; [exact IHA|exact BadA|exact GA|exact P|exact FA|exact SA|exact LA|exact Analysis].
    + destruct (simpleOp (leafContext (core c)) a) as [oa|] eqn:OA.
      * assert (BadB : Fails b l).
        { destruct Failure as [H|H]; [exfalso; eapply simple_not_fails; [eapply simpleOp_simple; exact OA|exact H]|exact H]. }
        destruct (gen c b dst fr) as [cb|] eqn:GB; [|discriminate].
        cbn [option_map] in Code; inversion Code; subst cc code.
        eapply generated_error_suffix; [exact IHB|exact BadB|exact GB|exact P|exact FB|exact SB|exact LB|exact Analysis].
      * destruct fr as [|tmp rest]; [discriminate|].
        destruct (gen c a dst (tmp::rest)) as [ca|] eqn:GA; [|discriminate].
        destruct (gen c b tmp rest) as [cb|] eqn:GB; [|discriminate].
        cbn [obind option_map] in Code; inversion Code; subst cc code.
        eapply generated_pair_error; [exact IHA|exact IHB|exact Failure|exact GA|exact GB|exact P|
          exact FA|exact FB|exact SA|exact SB|exact LA|exact LB|exact Analysis|exact (pre_distinct P)| |auto|].
        -- pose proof (pre_distinct P) as ND; inversion ND; assumption.
        -- unfold allowed; cbn [In]; auto.
Qed.
Print Assumptions genCmp_error.
End AguaLGenCompareErrorFrames.
