(** Open one common function type to compare lambda bodies. The
    annotation of the second lambda may use another, convertible,
    domain. The comparison runs in the first telescope. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence.
From Joint Require Import StratChain StratEndpoints StratUnique SepCancel
  SubjectSpine ReadBinders StrengthSteps EmptyKernel StrengthNorm.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation E := venv_empty.
Local Abbreviation cl := (VEnvWF_closed VEnvWF_empty).

Theorem compare_lam_iff {U G A b C d T} :
  VCtxWF E U G -> VHasType E U G (VLam A b) T -> VHasType E U G (VLam C d) T ->
  VCtxWF E U (A :: G) /\
  (exists R, VHasType E U (A :: G) b R /\ VHasType E U (A :: G) d R) /\
  (VIsDefEqU E U (A :: G) b d <-> VIsDefEqU E U G (VLam A b) (VLam C d)).
Proof.
  intros wg tx ty.
  destruct (small_lambda wg tx) as [u [R [ha [hb [p ab]]]]].
  destruct (small_lambda wg ty) as [v [S [hc [hd [q cd]]]]].
  pose proof (strat_empty_sorted_trans wg (ex_intro _ p ab)
    (ex_intro _ q (VDF_symm cd))) as eq.
  destruct (@empty_sorted_pi _ _ _ _ _ _ wg eq) as [[s dom] [t fib]].
  pose proof (VDF_defeqDF (VDF_symm fib) (VIsDefEq_defeqDF_l cl (VDF_symm dom) hd))
    as moved.
  pose proof (strat_cons wg ha) as wa.
  split; [exact wa|]. split; [exists R; auto|]. split.
  - intro h. exists (VForallE A R).
    exact (VDF_lamDF dom (empty_align wa hb h)).
  - intro h. exact (proj2 (lambda_components empty_sorted_pi wg h)).
Qed.

Theorem compare_eta_iff {U G A b y T} :
  VCtxWF E U G -> VHasType E U G (VLam A b) T -> VHasType E U G y T ->
  VCtxWF E U (A :: G) /\
  (exists R, VHasType E U (A :: G) b R /\ VHasType E U (A :: G) (fresh_apply y) R) /\
  (VIsDefEqU E U (A :: G) b (fresh_apply y) <-> VIsDefEqU E U G (VLam A b) y).
Proof.
  intros wg tx ty.
  destruct (small_lambda wg tx) as [u [R [ha [hb [p ab]]]]].
  pose proof (VDF_defeqDF (VDF_symm ab) ty) as hy.
  pose proof (strat_cons wg ha) as wa.
  split; [exact wa|]. split; [exists R; exact (conj hb (eta_typed hy))|]. split.
  - intro h. exists (VForallE A R).
    exact (VDF_trans (VDF_lamDF ha (empty_align wa hb h)) (VDF_eta hy)).
  - intro h. exact (proj2 (lambda_against empty_sorted_pi wg h)).
Qed.

Theorem compare_pi_iff {U G A B C D} :
  VCtxWF E U G -> VIsType E U G A -> VIsType E U (A :: G) B ->
  (VIsDefEqU E U G A C /\ VIsDefEqU E U (A :: G) B D <->
   VIsDefEqU E U G (VForallE A B) (VForallE C D)).
Proof.
  intros wg [u ha] [v hb]. split.
  - intros [ac bd]. eexists.
    exact (VDF_forallEDF (empty_align wg ha ac) (empty_align (strat_cons wg ha) hb bd)).
  - intros h. destruct (compare_products empty_sorted_pi wg h)
      as [[s dom] [t body]].
    split; eexists; eassumption.
Qed.

Print Assumptions compare_lam_iff.
Print Assumptions compare_eta_iff.
Print Assumptions compare_pi_iff.
