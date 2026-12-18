(** Decisions on untrusted contexts, expressions and types.
    The conjunctions matter because well-formedness of contexts
    is an independent predicate in the source calculus. *)
From Joint Require Export EquationsValidation StratDecGeneral StrengthDecide.
From Joint Require Import StrengthDecSearch.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation E := venv_empty.

Lemma contextRun_mono {U G} :
  forall n m b, contextRun runGeneral n U G = Some b -> n <= m ->
    contextRun runGeneral m U G = Some b.
Proof.
  intros n m b h le. exact (@contextRun_stable _ n m U G general_stable le b h).
Qed.

Lemma validateTerm_mono {U G x} :
  forall n m b, validateTerm runGeneral n U G x = Some b -> n <= m ->
    validateTerm runGeneral m U G x = Some b.
Proof.
  intros n m b h le. exact (@validateTerm_stable _ n m U G x general_stable le b h).
Qed.

Lemma validateType_mono {U G x} :
  forall n m b, validateType runGeneral n U G x = Some b -> n <= m ->
    validateType runGeneral m U G x = Some b.
Proof.
  intros n m b h le. exact (@validateType_stable _ n m U G x general_stable le b h).
Qed.

Theorem contextRun_exact {n U G b} :
  contextRun runGeneral n U G = Some b -> (b = true <-> VCtxWF E U G).
Proof.
  exact (@settles_sound _ _ n b (@contextRun_complete _ U G general_correct) contextRun_mono).
Qed.

Theorem validateTerm_exact {n U G x b} :
  validateTerm runGeneral n U G x = Some b ->
  (b = true <-> VCtxWF E U G /\ VExprWF E U G x).
Proof.
  exact (@settles_sound _ _ n b (@validateTerm_complete _ U G x general_correct) validateTerm_mono).
Qed.

Theorem validateType_exact {n U G x b} :
  validateType runGeneral n U G x = Some b ->
  (b = true <-> VCtxWF E U G /\ VIsType E U G x).
Proof.
  exact (@settles_sound _ _ n b (@validateType_complete _ U G x general_correct) validateType_mono).
Qed.

Definition decide_context U G : {VCtxWF E U G} + {~ VCtxWF E U G} :=
  settles_dec (@contextRun_complete _ U G general_correct) contextRun_mono.

Definition decide_expr U G x :
  {VCtxWF E U G /\ VExprWF E U G x} + {~ (VCtxWF E U G /\ VExprWF E U G x)} :=
  settles_dec (@validateTerm_complete _ U G x general_correct) validateTerm_mono.

Definition decide_type U G x :
  {VCtxWF E U G /\ VIsType E U G x} + {~ (VCtxWF E U G /\ VIsType E U G x)} :=
  settles_dec (@validateType_complete _ U G x general_correct) validateType_mono.

Print Assumptions contextRun_exact.
Print Assumptions validateTerm_exact.
Print Assumptions validateType_exact.
Print Assumptions decide_context.
Print Assumptions decide_expr.
Print Assumptions decide_type.
