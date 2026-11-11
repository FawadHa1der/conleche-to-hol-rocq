(** Canonical class parameters inherit the block's exact annotations.
    The actual post-substitution range guard rules out unresolved source
    variables; their annotations cannot introduce an unrelated context. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  SourceVariableBindings.
Import ListNotations.
Unset Implicit Arguments.
Module ClassParameterBindings.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck SourceVariableBindings.
Theorem replaced:forall e params,Forall(Known params)params->
  fvarRange(replaceFVars(nth_error params)e)<=length params->Known params(replaceFVars(nth_error params)e).
Proof.
  induction e;intros params known range;cbn[replaceFVars]in *;
    try(solve[intros i ty member;contradiction]).
  - destruct(nth_error params n)as[v|]eqn:found.
    + exact(proj1(Forall_forall _ _)known v(nth_error_In _ _ found)).
    + cbn[fvarRange]in range;apply nth_error_None in found;lia.
  - apply known_app;split;[apply IHe1|apply IHe2];try exact known;cbn[fvarRange]in range;lia.
  - change(Known params(EApp(replaceFVars(nth_error params)e1)(replaceFVars(nth_error params)e2))).
    apply known_app;split;[apply IHe1|apply IHe2];try exact known;cbn[fvarRange]in range;lia.
  - change(Known params(EApp(replaceFVars(nth_error params)e1)(replaceFVars(nth_error params)e2))).
    apply known_app;split;[apply IHe1|apply IHe2];try exact known;cbn[fvarRange]in range;lia.
  - change(Known params(EApp(replaceFVars(nth_error params)e1)
      (EApp(replaceFVars(nth_error params)e2)(replaceFVars(nth_error params)e3)))).
    apply known_app;split;[apply IHe1;[exact known|cbn[fvarRange]in range;lia]|].
    apply known_app;split;[apply IHe2|apply IHe3];try exact known;cbn[fvarRange]in range;lia.
  - exact(IHe params known range).
Qed.
Theorem key:forall np params input output,Forall(Known params)params->length params=np->
  classKeyOf np params input=ret output->Forall(Known params)(classArgs output).
Proof.
  intros np params input output known count run;unfold classKeyOf in run;
    apply bind_ok in run as[[][guarded result]];inversion result;subst output.
  apply guard_ok in guarded as[guarded _];unfold classKeyCanon;cbn[classArgs].
  apply Forall_map;apply Forall_forall;intros e belongs;apply replaced;[exact known|].
  pose proof(proj1(forallb_forall _ _)guarded(targetCanonParams params e)
    ltac:(unfold classKeyCanon;cbn[classArgs];apply in_map;exact belongs))as scope.
  apply andb_true_iff in scope as[_ range];apply Nat.leb_le in range;rewrite count;exact range.
Qed.
Theorem keys:forall inputs np params outputs,Forall(Known params)params->length params=np->
  resultMapM(classKeyOf np params)inputs=ret outputs->Forall(fun key=>Forall(Known params)(classArgs key))outputs.
Proof.
  induction inputs;intros np params outputs known count run;cbn[resultMapM]in run.
  - inversion run;constructor.
  - apply bind_ok in run as[k[head run]];apply bind_ok in run as[rest[tail result]];inversion result;subst outputs.
    constructor;[exact(key np params a k known count head)|exact(IHinputs np params rest known count tail)].
Qed.
End ClassParameterBindings.
Print Assumptions ClassParameterBindings.keys.
