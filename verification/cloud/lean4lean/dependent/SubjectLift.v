(** Untyped reflection of one or many pattern-free reduction steps
    through an arbitrary de Bruijn lift. No context relation required. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping PatternConfluence.
Set Implicit Arguments.
Unset Strict Implicit.

Theorem par_unlift {n k x y} :
  VParRed (vliftN n k x) y ->
  exists z, y = vliftN n k z /\ VParRed x z.
Proof.
  intro r. remember (vliftN n k x) as t eqn:eq in r. revert k x eq.
  induction r as [i|u|c ls|f g a b _ ih _ ka|A A' b b' _ ih _ kb
    |A A' B B' _ ih _ kb|A b b' a a' _ ih _ ka];
    intros k x eq; destruct x as [j|v|d us|p q|X Y|X Y];
    cbn [vliftN] in eq; try discriminate; injection eq as eq; subst.
  - exists (VBVar j). split; [reflexivity|constructor].
  - exists (VSort v). split; [reflexivity|constructor].
  - exists (VConst d us). split; [reflexivity|constructor].
  - destruct (ih k p eq_refl) as [g' [-> rg]].
    destruct (ka k q eq_refl) as [b' [-> rb]].
    exists (VApp g' b'). split; [reflexivity|now constructor].
  - destruct (ih k X eq_refl) as [P [-> rp]].
    destruct (kb (S k) Y eq_refl) as [Q [-> rq]].
    exists (VLam P Q). split; [reflexivity|now constructor].
  - destruct (ih k X eq_refl) as [P [-> rp]].
    destruct (kb (S k) Y eq_refl) as [Q [-> rq]].
    exists (VForallE P Q). split; [reflexivity|now constructor].
  - destruct p as [j|v|d us|f t|X Y|X Y]; cbn [vliftN] in eq; try discriminate.
    injection eq as eq; subst.
    destruct (ih (S k) Y eq_refl) as [P [-> rp]].
    destruct (ka k q eq_refl) as [Q [-> rq]].
    exists (vinst0 P Q). split; [symmetry; apply vliftN_vinst0|now apply VPR_beta].
Qed.

Theorem par_star_unlift {n k x y} :
  VParRedStar (vliftN n k x) y ->
  exists z, y = vliftN n k z /\ VParRedStar x z.
Proof.
  intro r. remember (vliftN n k x) as t eqn:eq in r. revert x eq.
  induction r as [a|a b c ab bc ih]; intros x ->.
  - exists x. now constructor; [|constructor].
  - destruct (par_unlift ab) as [f [-> h]].
    destruct (ih f eq_refl) as [g [-> m]].
    exists g. split; [reflexivity|exact (VPRS_step h m)].
Qed.

Section Head.
Context {U : nat} {G : list VExpr}.
Local Abbreviation Step := (VWHRed venv_empty U vpat_empty G).
Local Abbreviation Steps := (VWHRedS venv_empty U vpat_empty G).

Theorem wh_unlift {n k x y} :
  Step (vliftN n k x) y -> exists z, y = vliftN n k z /\ Step x z.
Proof.
  intro r. remember (vliftN n k x) as t eqn:eq in r. revert x eq.
  induction r as [f g a _ ih|f a b major|A b a|p r e m1 m2 pat]; intros x eq.
  - destruct x as [j|v|d us|p q|X Y|X Y]; cbn [vliftN] in eq; try discriminate.
    injection eq as eq; subst.
    destruct (ih p eq_refl) as [g' [-> rg]].
    exists (VApp g' q). split; [reflexivity|now apply VWHR_app].
  - contradiction (VIsMajorPremise_vpat_empty major).
  - destruct x as [j|v|d us|p q|X Y|X Y]; cbn [vliftN] in eq; try discriminate.
    destruct p as [j|v|d us|f t|X Y|X Y]; cbn [vliftN] in eq; try discriminate.
    injection eq as eq; subst.
    exists (vinst0 Y q). split; [symmetry; apply vliftN_vinst0|apply VWHR_beta].
  - contradiction.
Qed.

Theorem wh_star_unlift {n k x y} :
  Steps (vliftN n k x) y -> exists z, y = vliftN n k z /\ Steps x z.
Proof.
  intro r. induction r as [|a b _ ih r].
  - exists x. split; [reflexivity|exact VRTC_rfl].
  - destruct ih as [f [-> h]].
    destruct (wh_unlift r) as [g [-> m]].
    exists g. split; [reflexivity|exact (VRTC_tail h m)].
Qed.

Theorem wh_sort_unlift {n k x u} :
  Steps (vliftN n k x) (VSort u) -> Steps x (VSort u).
Proof.
  intro r. destruct (wh_star_unlift r) as [t [eq s]].
  destruct t; cbn [vliftN] in eq; try discriminate. now injection eq as ->.
Qed.

Theorem wh_pi_unlift {n k x A B} :
  Steps (vliftN n k x) (VForallE A B) ->
  exists X Y, A = vliftN n k X /\ B = vliftN n (S k) Y /\ Steps x (VForallE X Y).
Proof.
  intro r. destruct (wh_star_unlift r) as [t [eq s]].
  destruct t; cbn [vliftN] in eq; try discriminate.
  injection eq as -> ->. eexists; eexists; repeat split; exact s.
Qed.
End Head.

Print Assumptions par_unlift.
Print Assumptions par_star_unlift.
Print Assumptions wh_unlift.
Print Assumptions wh_star_unlift.
Print Assumptions wh_sort_unlift.
Print Assumptions wh_pi_unlift.
