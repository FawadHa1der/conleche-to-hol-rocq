(** Both optimized and stack fallback value errors retain their exact
    register/temporary footprint, including valInto destination conflicts. *)
From Stdlib Require Import Strings.String.
From ConLeche Require Import X64Words X64 X64Frames X64FullExit AguaL AguaLOperands AguaLCompileExpr AguaLExprContract AguaLExprErrorFrames
  AguaLTierIndex AguaLBoundsOnly AguaLErrorFacts AguaLGen AguaLGenContract AguaLGenFramedErrorContract AguaLGenErrorFrames AguaLGenInto AguaLGenIntoFrames
  AguaLCompileContext AguaLCompileValues AguaLValueRefinement.
Import X64Words X64 X64Frames X64FullExit AguaLOperands AguaLCompileExpr AguaLExprContract AguaLExprErrorFrames
  AguaLTierIndex AguaLBoundsOnly AguaLErrorFacts AguaLGen AguaLGenContract AguaLGenFramedErrorContract AguaLGenErrorFrames AguaLGenInto AguaLGenIntoFrames
  AguaLCompileContext AguaLCompileValues AguaLValueRefinement.
Set Implicit Arguments.
Module AguaLValueErrorFrames.
Theorem valInto_error_frame c w l e r fr d err budget : AguaL.evalE e l=AguaL.Error err -> ValuePre c w l d e r fr budget ->
  Analysis (genContext c) l -> FullExits (valInto c r fr e) "ca_error"%string (valueRegs r fr) (valueMem c d e) d.
Proof.
  intros E [Expr Into] A; unfold valInto; destruct (genInto c r fr e) as [code|] eqn:Gen.
  - apply full_exits_register; eapply X64RegisterExit.X64RegisterExit.reg_exits_weaken; [apply value_allowed|].
    eapply genInto_error_frame; [exact Gen|exact E|exact Into|exact (pre_layouts Expr)|exact A].
  - destruct (loadInto (leafContext (exprContext c)) r e) as [code|] eqn:Load.
    + exfalso; eapply simple_no_error; [eapply loadInto_simple,Load|exact E].
    + apply full_exits_suffix,full_exits_memory; [intros q S; right; exact S|].
      exact (@compileE_error_frame (exprContext c) w l e 0 budget d err E Expr).
Qed.
Theorem valRax_error_frame c w l e fr d err budget : AguaL.evalE e l=AguaL.Error err -> RaxPre c w l d e fr budget ->
  Analysis (genContext c) l -> FullExits (valRax c fr e) "ca_error"%string (valueRegs RAX fr) (valueMem c d e) d.
Proof.
  intros E [Expr Gen] A; unfold valRax; destruct (gen (genContext c) e RAX fr) as [code|] eqn:Code.
  - apply full_exits_register; eapply X64RegisterExit.X64RegisterExit.reg_exits_weaken; [apply value_allowed|].
    exact (@gen_error_correct (genContext c) w l e RAX fr d code err Code E Gen (pre_layouts Expr) A).
  - apply full_exits_memory; [intros q S; right; exact S|].
    exact (@compileE_error_frame (exprContext c) w l e 0 budget d err E Expr).
Qed.
Print Assumptions valInto_error_frame.
Print Assumptions valRax_error_frame.
End AguaLValueErrorFrames.
