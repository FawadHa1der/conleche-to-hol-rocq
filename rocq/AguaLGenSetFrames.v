(** Exact genSet errors retain register frames across in-place, allocated and spilled-local choices. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64 X64Parse X64Hoare X64Frames X64RegFrame X64FullFrame X64RegisterExit
  AguaL AguaLOperands AguaLLeafObservation AguaLCompileExpr AguaLExprFacts AguaLExprBinary AguaLScalar AguaLErrorFacts
  AguaLGen AguaLGenObserve AguaLGenContract AguaLGenCorrect AguaLGenFramedErrorContract AguaLGenErrorFrames AguaLGenInto AguaLGenStoreValue
  AguaLCompileContext AguaLCompileValues AguaLCompileStores AguaLLocalTarget AguaLLocalUpdate AguaLInPlaceAlu AguaLInPlaceCorrect AguaLInPlaceErrorFrames.
Import ListNotations X64 X64Parse X64Hoare X64Frames X64RegFrame X64FullFrame X64RegisterExit
  AguaLOperands AguaLLeafObservation AguaLCompileExpr AguaLExprFacts AguaLExprBinary AguaLScalar AguaLErrorFacts
  AguaLGen AguaLGenObserve AguaLGenContract AguaLGenCorrect AguaLGenFramedErrorContract AguaLGenErrorFrames AguaLGenInto AguaLGenStoreValue
  AguaLCompileContext AguaLCompileValues AguaLCompileStores AguaLLocalTarget AguaLLocalUpdate AguaLInPlaceAlu AguaLInPlaceCorrect AguaLInPlaceErrorFrames.
Set Implicit Arguments.
From ConLeche Require Import AguaLGenSet AguaLGenIntoFrames.
Import AguaLGenSet AguaLGenIntoFrames.
Module AguaLGenSetFrames.
Theorem genSet_error_frame c w l x e d err code : genSet c x e=Some code -> AguaL.evalE e l=AguaL.Error err ->
  SetPre c w l d x e -> Analysis (genContext c) l -> RegExits code "ca_error"%string (regUnion (fun r=>In r (pool c)) (localRegisters c x)) d.
Proof.
  intros Code Eval P Analysis; unfold genSet in Code; destruct (genInPlace c x e) as [inplace|] eqn:Inplace.
  - inversion Code; subst code; eapply reg_exits_weaken with (A:=fun r=>In r (pool c)); [intros r H; left; exact H|]. eapply genInPlace_error_frame; [exact Inplace|exact Eval|exact (set_pool P)|exact (set_layout P)|exact Analysis].
  - pose proof (set_destination P) as Dest; destruct (lookupAlloc x (allocation c)) as [r|] eqn:Alloc.
    + eapply reg_exits_weaken with (A:=allowed r (pool c)).
      * intros q [Eq|Q]; [right; unfold localRegisters; rewrite Alloc; unfold oneReg; congruence|left; exact Q].
      * eapply genInto_error_frame; [exact Code|exact Eval|exact Dest|exact (set_layout P)|exact Analysis].
    + destruct (simpleOp (leafContext (exprContext c)) e) as [o|] eqn:Simple.
      * exfalso; eapply simple_no_error; [eapply simpleOp_simple; exact Simple|exact Eval].
      * destruct (gen (genContext c) e RAX (without RAX (pool c))) as [body|] eqn:Gen; [|discriminate].
        inversion Code; subst code; apply reg_exits_suffix.
        eapply reg_exits_weaken with (A:=allowed RAX (without RAX (pool c))); [intros r H; left; apply rax_pool_subset,H|].
        exact (@gen_error_correct (genContext c) w l e RAX (without RAX (pool c)) d body err Gen Eval Dest (set_layout P) Analysis).
Qed.
Print Assumptions genSet_error_frame.
End AguaLGenSetFrames.
