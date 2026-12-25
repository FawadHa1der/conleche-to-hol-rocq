(** The generated rule-validation graph reaches one additional IW
    writer, strip_lams. Check every other edge against the unchanged
    workspace call grammar, including arities of the vector builders. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat Arith.Wf_nat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLStage AguaCheckerSourceProgram
  AguaLPendingIwPrefix AguaLPendingIwRecPlan AguaLPendingIwRecCalls
  AguaLPendingIwRecDrivers AguaLPendingRuleRestoreBridgeStrip.
Import ListNotations X64Words AguaL AguaLStage AguaLPendingIwPrefix.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLPendingRuleRestoreBridgeGraph.
Local Notation P := AguaCheckerSourceProgram.

Definition driver f := existsb (String.eqb f)
  ["class_recs_rules_ok";"class_recs_rules_ok_go";"class_rules_ok";"class_rules_ok_one";
   "class_rule_ok";"class_rule_ok_guards";"class_gen_rule";"class_gen_rule_body";
   "class_gen_rule_pvars_go";"class_gen_rule_calls_go";"class_gen_rule_call1";
   "class_gen_rule_call1_tail";"class_gen_rule_call1_close";"class_gen_rule_close"].

Definition allowed f n := driver f ||
  (String.eqb f "strip_lams" || AguaLPendingIwRecCalls.allowed f n).

Lemma checked : AguaLPendingIwRecPlan.check allowed driver P = true.
Proof. vm_compute. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram exec invoke run.
Theorem grows f k args m vs t :
  allowed f (List.length args) = true ->
  run P k f args m = Ok (vs,t) -> Grows m t.
Proof.
  revert f args m vs t.
  induction k as [k IH] using lt_wf_ind.
  assert (Ready : AguaLPendingIwRecPlan.Below allowed k).
  { intros l Lt. exact (IH l Lt). }
  intros f args m vs t Safe Run. unfold allowed in Safe.
  apply orb_true_iff in Safe as [Ordinary|Other].
  - exact (AguaLPendingIwRecPlan.ordinary allowed driver k f args m vs t
      checked Ready Ordinary Run).
  - apply orb_true_iff in Other as [Strip|Base].
    + apply String.eqb_eq in Strip. subst f.
      exact (AguaLPendingRuleRestoreBridgeStrip.strip k args m vs t Run).
    + exact (AguaLPendingIwRecDrivers.run_grows f k args m vs t Base Run).
Qed.

Theorem rules k args m vs t :
  run P k "class_recs_rules_ok" args m = Ok (vs,t) -> Grows m t.
Proof. exact (grows "class_recs_rules_ok" k args m vs t eq_refl). Qed.
End AguaLPendingRuleRestoreBridgeGraph.
Print Assumptions ConLeche.AguaLPendingRuleRestoreBridgeGraph.AguaLPendingRuleRestoreBridgeGraph.checked
  ConLeche.AguaLPendingRuleRestoreBridgeGraph.AguaLPendingRuleRestoreBridgeGraph.grows
  ConLeche.AguaLPendingRuleRestoreBridgeGraph.AguaLPendingRuleRestoreBridgeGraph.rules.
