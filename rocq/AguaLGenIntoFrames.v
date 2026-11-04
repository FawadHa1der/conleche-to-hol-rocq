(** Register-conflict assignment errors preserve the exact destination/pool frame. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import X64Words X64 X64Hoare X64RegFrame X64RegisterExit AguaL AguaLExprFacts
  AguaLGen AguaLGenContract AguaLGenCorrect AguaLGenFramedErrorContract AguaLGenErrorFrames AguaLBoundsOnly
  AguaLCompileContext AguaLCompileValues.
Import ListNotations X64Words X64 X64Hoare X64RegFrame X64RegisterExit AguaLExprFacts
  AguaLGen AguaLGenContract AguaLGenCorrect AguaLGenFramedErrorContract AguaLGenErrorFrames AguaLBoundsOnly
  AguaLCompileContext AguaLCompileValues.
Set Implicit Arguments.
From ConLeche Require Import AguaLGenInto.
Import AguaLGenInto.
Module AguaLGenIntoFrames.
Theorem genInto_error_frame c w l e r fr d err code : genInto c r fr e=Some code ->
  AguaL.evalE e l=AguaL.Error err -> IntoPre c w l d e r fr -> Layouts (exprContext c) e -> Analysis (genContext c) l ->
  RegExits code "ca_error"%string (allowed r fr) d.
Proof.
  unfold genInto,IntoPre; destruct (readsReg (allocation c) r e) eqn:Read; intros G E P L A.
  - destruct (containsReg RAX fr) eqn:Contains; [|discriminate].
    destruct (gen (genContext c) e RAX (without RAX fr)) as [body|] eqn:Body; [|discriminate].
    inversion G; subst code; apply reg_exits_suffix; eapply reg_exits_weaken; [apply into_allowed,Contains|]. exact (@gen_error_correct (genContext c) w l e RAX (without RAX fr) d body err Body E P L A).
  - exact (@gen_error_correct (genContext c) w l e r fr d code err G E P L A).
Qed.
Print Assumptions genInto_error_frame.
End AguaLGenIntoFrames.
