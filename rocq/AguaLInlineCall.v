(** The actual inlined call executes zeroing, parameter assignment and exit
    conversion, and produces the original callee's result in the caller's
    frame. Definite-assignment agreement discharges partial initialization. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import AguaL AguaLDefAssign AguaLDefAssignAgreement
  AguaLInlineShift AguaLInlineState AguaLInlineBounds AguaLInlineConvert AguaLInlineInitialization
  AguaLInlineInitialAgreement AguaLInlineConversionExec AguaLInlineBody AguaLInlineCallerPost.
Import ListNotations AguaL AguaLDefAssign AguaLDefAssignAgreement
  AguaLInlineShift AguaLInlineState AguaLInlineBounds AguaLInlineConvert AguaLInlineInitialization
  AguaLInlineInitialAgreement AguaLInlineConversionExec AguaLInlineBody AguaLInlineCallerPost.
Set Implicit Arguments.
Module AguaLInlineCall.
Lemma caller_result_agreement caller xs N D E a b : Related (Post N D E) a b -> callerResult caller xs a=callerResult caller xs b.
Proof.
  destruct a as [[r s]|err],b as [[rr t]|err']; cbn [Related callerResult]; try contradiction.
  - intros [Eq [[Heap Loc] More]]; subst rr; rewrite Heap; reflexivity.
  - intros ->; reflexivity.
Qed.
Definition sourceInlineCall p fuel fd xs args caller :=
  bind (evalArgs args caller) (fun vs=>callerResult caller xs (exec p fuel (body fd) (State (heap caller) (localsInit vs)))).
Theorem inline_body_correct p q fuel o fd xs args code caller t :
  argsBound args<=o -> varsBound xs<=o -> inlineBody o fd xs args=Some code -> Below o caller t ->
  CallerRelated o (sourceInlineCall p (Datatypes.S fuel) fd xs args caller) (exec q (Datatypes.S fuel) code t).
Proof.
  intros ArgsBound VarsBound Code Rel; unfold inlineBody in Code.
  destruct (Nat.eqb (List.length args) (nparams fd)) eqn:Length; [|discriminate].
  rewrite ret_assign_empty in Code; cbn [optionBind] in Code.
  destruct (convert o xs (body fd) (defaultAssignment xs)) as [converted|] eqn:Convert;
    cbn [option_map] in Code; [|discriminate].
  inversion Code; subst code.
  unfold sourceInlineCall; cbn [exec step].
  rewrite zero_stmt_step; cbn [bind].
  rewrite (@param_stmt_step q (exec q fuel) o 0 args caller (zeroFrame o (needZero (nparams fd) (body fd)) t)
    ArgsBound (@zero_frame_below o (needZero (nparams fd) (body fd)) caller t Rel)).
  destruct (evalArgs args caller) as [vs|err] eqn:Args; cbn [bind]; [|reflexivity].
  assert (Count:List.length vs=nparams fd).
  { apply Nat.eqb_eq in Length; rewrite (@eval_args_length args caller vs Args); exact Length. }
  pose proof (@initialize_frame_exec p (Datatypes.S fuel) o (nparams fd) (body fd) vs caller t Count Rel) as Init.
  change (CallerRelated o (callerResult caller xs (exec p (Datatypes.S fuel) (body fd) (State (heap caller) (localsInit vs))))
    (exec q (Datatypes.S fuel) converted (initializeFrame o (nparams fd) (body fd) vs t))).
  rewrite (@caller_result_agreement caller xs _ _ _ _ _ Init).
  eapply (@converted_caller_result o caller xs q (exec q fuel)); [eapply vars_bound_member; exact VarsBound|].
  eapply (@convert_exec_correct p q (Datatypes.S fuel) o caller xs (body fd) (defaultAssignment xs) converted
    (calleeView o (initializeFrame o (nparams fd) (body fd) vs t)) (initializeFrame o (nparams fd) (body fd) vs t));
    [eapply vars_bound_member; exact VarsBound|exact Convert|].
  apply callee_view_shifted,initialize_frame_below; exact Rel.
Qed.
Theorem source_inline_call_step p fuel f fd xs args caller : lookup p f=Some fd ->
  step p (exec p fuel) (Call xs f args) caller=sourceInlineCall p fuel fd xs args caller.
Proof.
  intro Lookup; cbn [step]; unfold sourceInlineCall.
  destruct (evalArgs args caller) as [vs|err]; cbn [bind]; [|reflexivity].
  unfold invoke; rewrite Lookup; destruct (exec p fuel (body fd) (State (heap caller) (localsInit vs))) as [[r u]|err]; reflexivity.
Qed.
Print Assumptions inline_body_correct.
End AguaLInlineCall.
