(** Internal diagonal obstruction. The question is weak-head termination
    of p on the code of x, with p and x ranging over all proofs of P.
    We never require that quotation itself be definable. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows Reduction WeakHead Scope StratChain
  StratGeneric Spectrum Universal.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation bot := strat_bottom.
Local Abbreviation prop := (VSort VLZero).

Lemma beta_halts E U pat G A b q :
  target_halts E U pat G (VApp (VLam A b) q) <->
  target_halts E U pat G (vinst0 b q).
Proof.
  assert (unique : forall z, VWHRed E U pat G (VApp (VLam A b) q) z ->
    z = vinst0 b q).
  { intros z h. inversion h as [g g' x r|g x x' r _| |p t e m n _ r _]; subst.
    - exfalso. exact (VWHNF_lam r).
    - exfalso. exact (VIsMajorPremise_lam r).
    - reflexivity.
    - exfalso. exact (VPatternMatches_not_app_lam _ _ _ _ _ _ r). }
  split; intros [z [path normal]]; exists z; split; try assumption.
  - pose proof (VRTC_to_hd path) as hd.
    inversion hd; subst.
    + exfalso. exact (normal _ (VWHR_beta G A b q)).
    + match goal with h : VWHRed _ _ _ _ _ _ |- _ =>
        rewrite <- (unique _ h); now apply VRTC_of_hd end.
  - exact (VRTC_head (VWHR_beta G A b q) path).
Qed.

Definition challenge h a b :=
  VApp (VApp (VApp (VApp h a) b) (render omega)) (render identity).
Definition diag h := VLam bot (challenge (vlift h) (VBVar 0) (VBVar 0)).

Theorem diagonal_equation E U pat G h q :
  target_halts E U pat G (VApp (diag h) q) <->
  target_halts E U pat G (challenge h q q).
Proof.
  unfold diag. rewrite beta_halts.
  change (target_halts E U pat G
    (challenge (vinst0 (vlift h) q) (vliftN 0 0 q) (vliftN 0 0 q)) <-> target_halts E U pat G (challenge h q q)).
  now rewrite vinst0_vlift, vliftN_zero.
Qed.

Section Typed.
Context {E : VEnv} (wf : VEnvWF E) (one : at_number E 1)
  {U:nat} {G:list VExpr} (wg:VCtxWF E U G).

Lemma app_bot f x :
  VHasType E U G f bot -> VHasType E U G x bot -> VHasType E U G (VApp f x) bot.
Proof.
  intros tf tx. pose proof (strat_bottom_typed E U G) as b.
  pose proof (@strat_prop_product E U _ _ _ _ VLZero I b
    (strat_bottom_typed E U _)) as bb.
  exact (VHasType_app (prop_cast wf one wg b bb tf) tx).
Qed.
End Typed.

Section Problem.
Context {E:VEnv} {U:nat} {G:list VExpr} {P:VExpr}.
Local Abbreviation has := (fun x => VHasType E U G x P).
Variable pat : VPatRel.
Local Abbreviation halts := (target_halts E U pat G).
Variable quote : VExpr -> VExpr.

(** Only correctness on the diagonal would already be too much.
    A positive answer must discard the terminating branch. *)
Definition flips h :=
  forall p, has p ->
    (halts (VApp p (quote p)) <-> ~ halts (challenge h (quote p) (quote p))).

Context (wf:VEnvWF E) (one:at_number E 1) (wg:VCtxWF E U G)
  (formed:VHasType E U G P prop).

Theorem closed_application f x : has f -> has x -> has (VApp f x).
Proof.
  intros tf tx. pose proof (strat_bottom_typed E U G) as b.
  apply (prop_cast wf one wg b formed).
  exact (app_bot wf one wg (prop_cast wf one wg formed b tf)
    (prop_cast wf one wg formed b tx)).
Qed.

Theorem diagonal_typed h : has h -> has (diag h).
Proof.
  intro th. pose proof (strat_bottom_typed E U G) as b.
  pose proof (strat_cons wg b) as w.
  pose proof (strat_bottom_typed E U (bot :: G)) as b'.
  pose proof (@strat_prop_product E U _ _ _ _ VLZero I b b') as bb.
  pose proof (VIsDefEq_weak bot (VEnvWF_closed wf) (prop_cast wf one wg formed b th)) as ht.
  pose proof (@VHasType_bvar E U (bot :: G) 0 _ (VLookupZero bot G)) as var0.
  apply (prop_cast wf one wg bb formed).
  apply (VHasType_lam b). unfold challenge.
  apply (app_bot wf one w).
  1: apply (app_bot wf one w).
  1: exact (app_bot wf one w (app_bot wf one w ht var0) var0).
  - apply (render_prop wf one w (t:=omega)); [repeat split; apply le_n|exact b'].
  - apply (render_prop wf one w (t:=identity)); [apply le_n|exact b'].
Qed.

Theorem no_flip h : has h -> ~ flips h.
Proof.
  intros th answer.
  pose proof (answer _ (diagonal_typed th)) as a.
  rewrite diagonal_equation in a.
  assert (n : ~ halts (challenge h (quote (diag h)) (quote (diag h)))).
  { intro yes. exact (proj1 a yes yes). }
  exact (n (proj2 a n)).
Qed.
End Problem.

(** Ordinary two-input decider with literal Church booleans.
    Empty pattern reduction is deterministic on all raw syntax. *)
Definition yes := render (lam tt (lam tt (var 1))).
Definition no := render (lam tt (lam tt (var 0))).

Section Church.
Context {E:VEnv} {U:nat} {G:list VExpr} {P:VExpr}.
Local Abbreviation has := (fun x => VHasType E U G x P).
Local Abbreviation halts := (target_halts E U vpat_empty G).
Local Abbreviation path := (VWHRedS E U vpat_empty G).

Definition decides (quote:VExpr -> VExpr) h :=
  forall p x, has p -> has x ->
    let test := VApp (VApp h (quote p)) (quote x) in
    (halts (VApp p (quote x)) -> path test yes) /\
    (~ halts (VApp p (quote x)) -> path test no).

Lemma true_path f : path f yes ->
  path (VApp (VApp f (render omega)) (render identity)) (render omega).
Proof.
  intro r. refine (VRTC_trans (VWHRedS_app (render identity) (VWHRedS_app (render omega) r)) _).
  refine (VRTC_head (VWHR_app (render identity) (VWHR_beta G bot (VLam bot (VBVar 1)) (render omega))) _).
  exact (VRTC_single (VWHR_beta G bot (render omega) (render identity))).
Qed.

Lemma false_path f : path f no ->
  path (VApp (VApp f (render omega)) (render identity)) (render identity).
Proof.
  intro r. refine (VRTC_trans (VWHRedS_app (render identity) (VWHRedS_app (render omega) r)) _).
  refine (VRTC_head (VWHR_app (render identity) (VWHR_beta G bot (VLam bot (VBVar 0)) (render omega))) _).
  exact (VRTC_single (VWHR_beta G bot (VBVar 0) (render identity))).
Qed.

Lemma cannot_finish f : path f (render omega) -> ~ halts f.
Proof.
  intros r [y [s n]].
  revert r. refine (@VRTC_head_ind _ (VWHRed E U vpat_empty G)
    (fun x z => VWHNF E U vpat_empty G z ->
      path x (render omega) -> False) _ _ _ _ s n).
  - intros x nx h. pose proof (VWHNF_whRedS nx h) as eq.
    subst x. exact (nx _ (omega_loop E U G)).
  - intros x z y' step _ ih ny h.
    pose proof (VRTC_to_hd h) as hd. inversion hd as [|a b c first rest]; subst.
    + assert (z = render omega) by exact (VWHRed_vpat_empty_determ step (omega_loop E U G)).
      subst z. exact (ih ny VRTC_rfl).
    + rewrite (VWHRed_vpat_empty_determ step first) in ih. exact (ih ny (VRTC_of_hd rest)).
Qed.

Theorem no_decider quote h :
  VEnvWF E -> at_number E 1 -> VCtxWF E U G -> VHasType E U G P prop ->
  has h -> ~ decides quote h.
Proof.
  intros wf one wg formed th answer.
  pose proof (diagonal_typed wf one wg formed th) as td.
  destruct (answer _ _ td td) as [y n].
  rewrite diagonal_equation in y, n.
  assert (neg : ~ halts (challenge h (quote (diag h)) (quote (diag h)))).
  { intro yes'. exact (cannot_finish (true_path (y yes')) yes'). }
  exact (neg (ex_intro _ (render identity) (conj (false_path (n neg)) (@identity_normal E U G)))).
Qed.
End Church.

Print Assumptions beta_halts.
Print Assumptions diagonal_equation.
Print Assumptions app_bot.
Print Assumptions closed_application.
Print Assumptions diagonal_typed.
Print Assumptions no_flip.
Print Assumptions true_path.
Print Assumptions false_path.
Print Assumptions cannot_finish.
Print Assumptions no_decider.
