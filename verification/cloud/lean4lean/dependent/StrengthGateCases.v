(** A typed term and an untypable term can have identical results from
    [headRun] at every fuel budget. The common one-step reduct can be
    fixed in advance. This concerns checking raw input. *)
From Joint Require Import StrengthGate StrengthPureCases StrengthQueryCases NestRun Injectivity.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation E := venv_empty.

Lemma same_reduct U z :
  VExprWF E U [] z ->
  exists good bad,
    Clean U good /\ Clean U bad /\
    VWHRed E U vpat_empty [] good z /\ VWHRed E U vpat_empty [] bad z /\
    (forall n, headRun n good = headRun n bad) /\
    (forall A, VHasType E U [] good A <-> VHasType E U [] z A) /\
    ~ VExprWF E U [] bad.
Proof.
  intro hz. pose (p := VSort VLZero). pose (t := VSort (VLSucc VLZero)).
  assert (pos : ValidRequest [] U [] (ConvertAt p p t)).
  { split; [constructor|]. exists E. split; [constructor|].
    exact (conj I (VHasType_sort E U [] VLZero I)). }
  assert (neg : ~ ValidRequest [] U [] (ConvertAt p p p)).
  { intros [_ [F [hist [_ h]]]]. inversion hist; subst.
    pose proof (@VIsDefEq_uniqU E U [] p p p t p VEnvWF_empty empty_injectivity
      I (VHasType_sort E U [] VLZero I) h) as e.
    pose proof (@defeq_sort_inv E empty_injectivity U [] _ _ I e []) as impossible.
    discriminate. }
  assert (same : compileBound [] U = U) by apply Nat.max_0_r.
  pose proof (typed_clean hz) as clean.
  assert (clean' : Clean (compileBound [] U) z) by now rewrite same.
  pose proof (@gate_clean [] U [] t p p z clean') as cg.
  pose proof (@gate_clean [] U [] p p p z clean') as cb.
  pose proof (gate_raw [] U [] t p p z) as sg.
  pose proof (gate_raw [] U [] p p p z) as sb.
  pose proof (gate_exact [] U [] t p p z) as good.
  pose proof (gate_typed [] U [] p p p z) as bad.
  rewrite same in cg, cb, sg, sb, good, bad.
  exists (gate [] U [] t p p z), (gate [] U [] p p p z).
  split; [exact cg|]. split; [exact cb|]. split; [exact sg|]. split; [exact sb|].
  split; [intros [|n]; [reflexivity|now rewrite !gate_run]|].
  split; [intro A; rewrite good; tauto|rewrite bad; tauto].
Qed.

Theorem no_raw_trace_decision U (Z : Type) (observe : VExpr -> Z) (accept : Z -> Prop) :
  (forall x y, Clean U x -> Clean U y ->
    (forall n, headRun n x = headRun n y) -> observe x = observe y) ->
  ~ (forall x, Clean U x -> (accept (observe x) <-> VExprWF E U [] x)).
Proof.
  intros invariant decides.
  pose proof (strat_bottom_typed E U []) as t.
  destruct (@same_reduct U strat_bottom (ex_intro _ _ t))
    as [g [b [cg [cb [_ [_ [tr [ty bad]]]]]]]].
  apply bad. apply (proj1 (decides b cb)).
  rewrite <- (invariant g b cg cb tr). apply (proj2 (decides g cg)).
  exists (VSort VLZero). exact (proj2 (ty _) t).
Qed.

Module GateCases.
Import PureCases QueryCases.

(** Keep the declarations, open context, requested type and reduct
    fixed. Change only which implementation of id we apply. *)
Definition exampleGate f :=
  gate ids 0 [prop] prop f (VBVar 0) strat_bottom.

Theorem transparent_gate :
  VIsDefEq E 1 [] (exampleGate idApplication) strat_bottom prop.
Proof.
  destruct opaque_vs_transparent as [F [hist [wg [eq _]]]].
  apply (proj2 (gate_beta ids 0 [prop] prop idApplication (VBVar 0) strat_bottom prop)).
  split; [|apply strat_bottom_typed].
  split; [repeat constructor|]. exists F. exact (conj hist (conj wg eq)).
Qed.

Theorem opaque_gate :
  ~ VExprWF E 1 [] (exampleGate hiddenApplication).
Proof.
  intro ok.
  destruct opaque_vs_transparent as [F [hist [_ [_ [_ neq]]]]].
  destruct (proj1 (gate_typed ids 0 [prop] prop hiddenApplication
    (VBVar 0) strat_bottom) ok) as [[sup [D [hist' [_ eq]]]] _].
  assert (F = D) by exact (history_unique
    (proj2 (history_characterization F ids) (conj sup hist))
    (proj2 (history_characterization D ids) (conj sup hist'))).
  subst D. exact (neq eq).
Qed.

Example common_trace n :
  headRun (S n) (exampleGate idApplication) = headRun n strat_bottom /\
  headRun (S n) (exampleGate hiddenApplication) = headRun n strat_bottom.
Proof. split; apply gate_run. Qed.

(** Independent regression by directly executing the empty-signature
    checker on the compiler's output. *)
Example compiled_true :
  pureTermRun [] 24 1 [] (exampleGate idApplication) = Some true.
Proof. vm_compute. reflexivity. Qed.
Example compiled_false :
  pureTermRun [] 24 1 [] (exampleGate hiddenApplication) = Some false.
Proof. vm_compute. reflexivity. Qed.

Print Assumptions transparent_gate.
Print Assumptions opaque_gate.
Print Assumptions compiled_true.
Print Assumptions compiled_false.
End GateCases.

Print Assumptions same_reduct.
Print Assumptions no_raw_trace_decision.
