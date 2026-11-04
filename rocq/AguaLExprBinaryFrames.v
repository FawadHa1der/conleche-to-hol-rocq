(** Propagation of source errors through every binary/comparison lowering
    choice, including optimization that skips evaluation of a total leaf. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64FrameExit X64Frames AguaL AguaLTemps
  AguaLCompilerSimple AguaLCompilerCompose AguaLCompileExpr AguaLScalar AguaLExprInputs AguaLExprFacts
  AguaLExprContract AguaLFramedErrorContract AguaLErrorFacts AguaLSpillFramedPrefix.
Import ListNotations X64Words X64 X64FrameExit X64Frames AguaLTemps AguaLCompilerSimple
  AguaLCompilerCompose AguaLCompileExpr AguaLScalar AguaLExprInputs AguaLExprFacts AguaLExprContract
  AguaLFramedErrorContract AguaLErrorFacts AguaLSpillFramedPrefix.
Set Implicit Arguments.
Module AguaLExprBinaryFrames.
Theorem spill_right_framed ctx w l root a b k budget d va err tail :
  FramedErrorCorrect ctx w l b -> AguaL.evalE a l=AguaL.Ok va -> AguaL.evalE b l=AguaL.Error err ->
  Pre ctx w l d root k budget -> tempsE root=Nat.max (tempsE a) (1+tempsE b) ->
  Facts ctx w l d a -> Facts ctx w l d b ->
  Safe ctx w l d a (footprint ctx d root k) -> Safe ctx w l d b (footprint ctx d root k) ->
  Layouts ctx a -> Layouts ctx b ->
  FrameExits (compileE ctx a k++[movMR (tmp ctx k) RAX]++compileE ctx b (k+1)++tail)
    "ca_error"%string (footprint ctx d root k) d.
Proof.
  intros IH EA EB P Temp FA FB SA SB LA LB.
  rewrite app_assoc; eapply frame_exits_prefix.
  - eapply spill_prefix_framed; [exact EA|exact P|exact Temp|exact FA|exact FB|exact SA|exact SB|exact LA|exact LB].
  - intros t [PB F]; split; [exact F|]. apply frame_exits_suffix.
    eapply frame_exits_weaken with (A:=footprint ctx t b (k+1)).
    + unfold footprint; rewrite (frame_rsp F); apply temp_mono; [lia|]. rewrite Temp; pose proof (Nat.le_max_r (tempsE a) (1+tempsE b)); lia.
    + eapply IH; [exact EB|exact PB].
Qed.
Theorem binary_expression_framed ctx w l op a b :
  FramedErrorCorrect ctx w l a -> FramedErrorCorrect ctx w l b -> FramedErrorCorrect ctx w l (AguaL.Binary op a b).
Proof.
  intros IHA IHB k budget d err E P.
  destruct (pre_facts P) as [FA FB]; destruct (pre_safe P) as [SA SB]; destruct (pre_layouts P) as [LA LB].
  cbn [AguaL.evalE] in E; destruct (AguaL.evalE a l) as [va|errA] eqn:EA.
  - destruct (AguaL.evalE b l) as [vb|errB] eqn:EB; [discriminate|].
    cbn [compileE]; destruct (binSimple (leafContext ctx) op b) as [code|] eqn:B.
    + exfalso; eapply simple_no_error; [eapply binSimple_some_isSimple; exact B|exact EB].
    + pose proof (@binSimple_none_isComplex (leafContext ctx) op b B) as Complex.
      unfold fallbackBin; change (FrameExits (compileE ctx a k++[movMR (tmp ctx k) RAX]++compileE ctx b (k+1)++reloadBin op (tmpOff (localCount ctx) k)) "ca_error"%string (footprint ctx d (AguaL.Binary op a b) k) d).
      eapply spill_right_framed; [exact IHB|exact EA|exact EB|exact P|cbn [tempsE]; rewrite Complex; reflexivity|exact FA|exact FB|exact SA|exact SB|exact LA|exact LB].
  - cbn [compileE]; destruct (binSimple (leafContext ctx) op b) as [code|] eqn:B.
    + eapply child_error_framed; [exact IHA|exact EA|exact P| |exact FA|exact SA|exact LA].
      cbn [tempsE]; rewrite (@binSimple_some_isSimple (leafContext ctx) op b code B); lia.
    + unfold fallbackBin; eapply child_error_framed; [exact IHA|exact EA|exact P| |exact FA|exact SA|exact LA].
      cbn [tempsE]; rewrite (@binSimple_none_isComplex (leafContext ctx) op b B); apply Nat.le_max_l.
Qed.
Theorem compare_expression_framed ctx w l op a b :
  FramedErrorCorrect ctx w l a -> FramedErrorCorrect ctx w l b -> FramedErrorCorrect ctx w l (AguaL.CmpW op a b).
Proof.
  intros IHA IHB k budget d err E P.
  destruct (pre_facts P) as [FA FB]; destruct (pre_safe P) as [SA SB]; destruct (pre_layouts P) as [LA LB].
  cbn [compileE]; destruct (cmpIn ctx op a b) as [[cc instr]|] eqn:C.
  - destruct (@cmpIn_simple ctx op a b cc instr C) as [A B].
    destruct (simple_total a l A) as [va EA]; destruct (simple_total b l B) as [vb EB].
    cbn [AguaL.evalE] in E; rewrite EA,EB in E; discriminate.
  - cbn [AguaL.evalE] in E; destruct (AguaL.evalE a l) as [va|errA] eqn:EA.
    + destruct (AguaL.evalE b l) as [vb|errB] eqn:EB; [discriminate|].
      destruct (cmpSimple ctx b) as [code|] eqn:B.
      * exfalso; eapply simple_no_error; [eapply cmpSimple_simple; exact B|exact EB].
      * eapply spill_right_framed; [exact IHB|exact EA|exact EB|exact P| |exact FA|exact FB|exact SA|exact SB|exact LA|exact LB].
        cbn [tempsE]; rewrite (@cmpSimple_complex ctx b B); reflexivity.
    + destruct (cmpSimple ctx b) as [code|] eqn:B.
      * eapply child_error_framed; [exact IHA|exact EA|exact P| |exact FA|exact SA|exact LA].
        cbn [tempsE]; rewrite (@cmpSimple_simple ctx b code B); lia.
      * eapply child_error_framed; [exact IHA|exact EA|exact P| |exact FA|exact SA|exact LA].
        cbn [tempsE]; rewrite (@cmpSimple_complex ctx b B); apply Nat.le_max_l.
Qed.
Print Assumptions compare_expression_framed.
End AguaLExprBinaryFrames.
