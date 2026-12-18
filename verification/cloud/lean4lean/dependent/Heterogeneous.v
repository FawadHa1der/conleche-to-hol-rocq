(** Recovering a complete telescope from a closed classifier.
    The variable-headed final application delimits the telescope. It
    cannot compare equal to a further product, even if a telescope has
    impossible hypotheses. There is no input scope or length premise. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence.
From Joint Require Import StratChain StratClosed StratGeneric StratNeutral
  EmptyKernel Injectivity Classifier NestNeutral StratCodom SepCancel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Local Abbreviation E := venv_empty.
Local Abbreviation wf := VEnvWF_empty.

Lemma abstract_snoc G A t :
  strat_abstract (G ++ [A]) t = VForallE A (strat_abstract G t).
Proof. revert t. induction G; [reflexivity|intros; apply IHG]. Qed.

Lemma strip_outer U L R D F m n :
  VCtxWF E U D -> VIsDefEqCtx E U [] D F ->
  Neutral m -> Neutral n ->
  SortedEq E U D (strat_abstract (rev L) m) (strat_abstract (rev R) n) ->
  VCtxWF E U (rev L ++ D) /\
  VIsDefEqCtx E U [] (rev L ++ D) (rev R ++ F) /\
  SortedEq E U (rev L ++ D) m n.
Proof.
  revert R D F. induction L as [|a L ih]; intros [|b R] D F wd df nm nn h;
    cbn [rev] in *; rewrite ?abstract_snoc in h.
  - exact (conj wd (conj df h)).
  - exfalso. exact (strat_neutral_disjoint_pi wd nm h).
  - exfalso. destruct h as [s eq].
    exact (strat_neutral_disjoint_pi wd nn (ex_intro _ s (VDF_symm eq))).
  - destruct (empty_sorted_pi wd h) as [[s ab] rest].
    rewrite <- !app_assoc. exact (ih _ _ _ (strat_cons wd (VIsDefEq_refl_l ab))
      (VIsDefEqCtx_succ df ab) nm nn rest).
Qed.

Lemma strip_closed U G H m n :
  Neutral m -> Neutral n ->
  SortedEq E U [] (strat_abstract G m) (strat_abstract H n) ->
  VCtxWF E U G /\ VIsDefEqCtx E U [] G H /\ SortedEq E U G m n.
Proof.
  intros nm nn h.
  pose proof (@strip_outer U (rev G) (rev H) [] [] m n I
    (VIsDefEqCtx_zero _ _ _) nm nn) as k.
  rewrite !rev_involutive, !app_nil_r in k. exact (k h).
Qed.

Lemma pair_abstract U G H :
  VIsDefEqCtx E U [] G H ->
  forall t t', VIsDefEq E U G t t' (VSort VLZero) ->
    VIsDefEq E U [] (strat_abstract G t) (strat_abstract H t') (VSort VLZero).
Proof.
  induction 1 as [|G H a b u gh ih ab]; intros t t' h.
  - exact h.
  - apply ih. eapply VDF_defeqDF with (A := VSort (VLIMax u VLZero)).
    + apply VDF_sortDF; [split; [|exact I]|exact I|intro; reflexivity].
      eapply VIsDefEq_sort_r; [exact wf| |exact ab].
      exact (@VIsDefEqCtx_wf E U [] G H (VEnvWF_closed wf) I gh).
    + exact (VDF_forallEDF ab h).
Qed.

Lemma classified_parts {U G H T S x y} :
  SortedEq E U [] (classify G T x) (classify H S y) ->
  VIsDefEqCtx E U [] G H /\ SortedEq E U G T S /\ VIsDefEq E U G x y T.
Proof.
  intros eq.
  destruct (@strip_closed U (strat_predicate T :: G) (strat_predicate S :: H)
    _ _ (neu_app (vlift x) (neu_var 0)) (neu_app (vlift y) (neu_var 0)) eq)
    as [wpg [ctx [v body]]].
  inversion ctx as [|G' H' P Q u gh pq]; subst.
  pose proof (proj1 wpg) as wg.
  destruct (empty_sorted_pi wg (ex_intro _ u pq)) as [ts _].
  split; [exact gh|]. split; [exact ts|].
  destruct eq as [w h].
  destruct (@strat_open E U G (strat_generic T x) (strat_generic T x)
    wf empty_sorted_pi (ex_intro _ w (VIsDefEq_refl_l h))) as [_ [r ht]].
  pose proof (strat_neutral_argument (PatternParamsFor_empty empty_injectivity) wpg body)
    as arg.
  exact (empty_align wg (predicate_witness wg ht)
    (proj1 (@defeq_weakN_iff E empty_injectivity U 1 0 G (strat_predicate T :: G)
      x y wpg (VCtxLiftN_one (strat_predicate T) G)) arg)).
Qed.

Theorem classify_heterogeneous U G H T S x y :
  VIsDefEq E U [] (classify G T x) (classify H S y) (VSort VLZero) <->
  VIsDefEqCtx E U [] G H /\ SortedEq E U G T S /\ VIsDefEq E U G x y T.
Proof.
  split; [intro eq; exact (classified_parts (ex_intro _ VLZero eq))|].
  intros [gh [[v ts] xy]].
  exact (pair_abstract
    (VIsDefEqCtx_succ gh (VDF_forallEDF ts (VHasType_sort E U (T :: G) VLZero I)))
    (@VDF_appDF E U (strat_predicate T :: G) (VBVar 0) (VBVar 0)
      (vlift x) (vlift y) (vlift T) (VSort VLZero)
      (VDF_bvar (VLookupZero (strat_predicate T) G))
      (VIsDefEq_weak (strat_predicate T) (VEnvWF_closed wf) xy))).
Qed.

Print Assumptions strip_outer.
Print Assumptions strip_closed.
Print Assumptions pair_abstract.
Print Assumptions classified_parts.
Print Assumptions classify_heterogeneous.
