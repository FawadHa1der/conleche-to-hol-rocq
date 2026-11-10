(** One complete inlining round preserves every non-exhausted program
    outcome, with the source's explicit one-unit fuel allowance. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import AguaL AguaLInlineInitialization AguaLInlineRef AguaLInlinePass
  AguaLInlineCallerStep AguaLInlineFunctionFacts AguaLInlineRoundExec AguaLInlineIndex.
Import ListNotations AguaL AguaLInlineInitialization AguaLInlineRef AguaLInlinePass
  AguaLInlineCallerStep AguaLInlineFunctionFacts AguaLInlineRoundExec AguaLInlineIndex.
Set Implicit Arguments.
Module AguaLInlineRun.
Definition RunRef {A} (source target:result A) := match target with
  | Error OutOfFuel=>True|_=>source=target end.
Lemma run_ref_refl A (r:result A) : RunRef r r.
Proof. destruct r as [a|err]; [reflexivity|destruct err; cbn [RunRef]; auto]. Qed.
Lemma run_ref_trans A (a b c:result A) : RunRef a b -> RunRef b c -> RunRef a c.
Proof. destruct c as [v|err]; [cbn [RunRef]; intros R E; subst b; exact R|].
  destruct err; cbn [RunRef]; try tauto; intros R E; subst b; exact R. Qed.
Theorem round_run_ref env p q : EnvironmentSound env p ->
  (forall f,lookup q f=option_map (inlineFunction env) (lookup p f)) ->
  forall n f vs m,RunRef (run p (Datatypes.S n) f vs m) (run q n f vs m).
Proof.
  intros Env Lookup n f vs m; unfold run,invoke; rewrite Lookup.
  destruct (lookup p f) as [fd|] eqn:Found; [|apply run_ref_refl].
  cbn [option_map heap].
  destruct (inline_function_body env fd) as [choice [o [Sub [Bound [Body Arity]]]]].
  rewrite Body.
  pose proof (@round_exec_ref env p q Env Lookup n choice Sub (body fd) o
    (State m (localsInit vs)) (State m (localsInit vs)) Bound (below_self o _)) as Refine.
  destruct (exec q n (inlineStmt choice o (body fd)) (State m (localsInit vs))) as [[sig t]|err] eqn:Target.
  - destruct Refine as [s [Source [Memory Locals]]]; rewrite Source; cbn [bind heap RunRef].
    rewrite Memory; reflexivity.
  - destruct err; cbn [Ref] in Refine; [exact I| | |]; rewrite Refine; reflexivity.
Qed.
Theorem inline_round_run_ref threshold tree p n f vs m : indexTree p=Some tree ->
  RunRef (run p (Datatypes.S n) f vs m) (run (inlineRound threshold tree p) n f vs m).
Proof.
  intro Built; eapply round_run_ref; [eapply indexed_environment_sound; exact Built|apply inline_round_lookup].
Qed.
Print Assumptions inline_round_run_ref.
End AguaLInlineRun.
