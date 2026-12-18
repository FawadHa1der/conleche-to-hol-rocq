(** Exact decisions on arbitrary VExpr inputs under a well-formed
    context. No typing or scoping premise on the terms or on the
    requested type. Each fuelled computation also has a theorem for
    answers at any fuel for which the result is available. *)
From Joint Require Import StratDecSpec StratDecGeneral EquationsCheck
  StrengthValidate StrengthDecSearch.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation E := venv_empty.

Lemma general_stable : CompareStable runGeneral.
Proof. exact (@runGeneral_mono). Qed.

Lemma general_correct : CompareCorrect runGeneral.
Proof. exact (@runGeneral_complete). Qed.

Definition hasTypeRun := runHasType runGeneral.
Definition defEqURun := runDefEqU runGeneral.
Definition defEqRun := runDefEq runGeneral.

Theorem hasTypeRun_exact {U G x T n b} :
  VCtxWF E U G -> hasTypeRun n U G x T = Some b ->
  (b = true <-> VHasType E U G x T).
Proof.
  intros wg h. exact (settles_sound (@runHasType_complete _ general_correct U G x T wg)
    (fun _ _ _ => runHasType_stable general_stable) h).
Qed.

Theorem defEqURun_exact {U G x y n b} :
  VCtxWF E U G -> defEqURun n U G x y = Some b ->
  (b = true <-> VIsDefEqU E U G x y).
Proof.
  intros wg h. exact (settles_sound (@runDefEqU_complete _ general_correct U G x y wg)
    (fun _ _ _ => runDefEqU_stable general_stable) h).
Qed.

Theorem defEqRun_exact {U G x y T n b} :
  VCtxWF E U G -> defEqRun n U G x y T = Some b ->
  (b = true <-> VIsDefEq E U G x y T).
Proof.
  intros wg h. exact (settles_sound (@runDefEq_complete _ general_correct U G x y T wg)
    (fun _ _ _ => runDefEq_stable general_stable) h).
Qed.

Definition decide_has_type {U G} (wg : VCtxWF E U G) x T :
  {VHasType E U G x T} + {~ VHasType E U G x T} :=
  settles_dec (@runHasType_complete _ general_correct U G x T wg)
    (fun _ _ _ => runHasType_stable general_stable).

Definition decide_defeq_u {U G} (wg : VCtxWF E U G) x y :
  {VIsDefEqU E U G x y} + {~ VIsDefEqU E U G x y} :=
  settles_dec (@runDefEqU_complete _ general_correct U G x y wg)
    (fun _ _ _ => runDefEqU_stable general_stable).

Definition decide_defeq {U G} (wg : VCtxWF E U G) x y T :
  {VIsDefEq E U G x y T} + {~ VIsDefEq E U G x y T} :=
  settles_dec (@runDefEq_complete _ general_correct U G x y T wg)
    (fun _ _ _ => runDefEq_stable general_stable).

Print Assumptions hasTypeRun_exact.
Print Assumptions defEqURun_exact.
Print Assumptions defEqRun_exact.
Print Assumptions decide_has_type.
Print Assumptions decide_defeq_u.
Print Assumptions decide_defeq.
