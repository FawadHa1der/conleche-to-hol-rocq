(** A pure environment may have arbitrary well-formed definitional
    extensions. Equality of two closed classifiers still reconstructs
    both telescopes, types and terms. Even an existentially typed
    equality suffices. No input formation derivations are required. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import StratChain StratClosed StratGeneric PurePi Pullback
  Injectivity Classifier Heterogeneous NestClassSpine NestNeutral.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Pure.
Context {E : VEnv} (p : VEnvPureWF E).
Let wf := VEnvPureWF_wf p.
Let inj := pure_injectivity p.
Let pi := pure_pi_sorted p.

Lemma pure_predicate_witness {U G T x v} :
  VCtxWF E U G -> VHasType E U G (strat_generic T x) (VSort v) ->
  VHasType E U G x T.
Proof.
  intros wg h.
  destruct (VHasType_forallE_inv wf h) as [pred [u body]].
  pose (P := strat_predicate T).
  assert (wp : VCtxWF E U (P :: G)) by exact (conj wg pred).
  destruct (VHasType_app_inv wf wp body) as [A [B [hp hx]]].
  pose proof (@VHasType_bvar E U (P :: G) 0 _ (VLookupZero P G)) as var.
  destruct (pure_unique p wp hp var) as [w eq].
  destruct (@VIsDefEqU_forallE_inv E U (P :: G) A B (vlift T) (VSort VLZero)
    wf inj wp (ex_intro _ _ eq)) as [[s dom] _].
  exact (proj1 (@VHasType_weakN_iff E U 1 0 G (P :: G) x T wf inj wp
    (VCtxLiftN_one P G)) (VDF_defeqDF dom hx)).
Qed.

Lemma pure_strip_outer U L R D F m n :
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
  - exfalso. exact (neutral_pull_disjoint (pull_pure p) wd nm h).
  - exfalso. destruct h as [s eq].
    exact (neutral_pull_disjoint (pull_pure p) wd nn (ex_intro _ s (VDF_symm eq))).
  - destruct (@pi _ _ _ _ _ _ wd h) as [[s ab] rest].
    rewrite <- !app_assoc. exact (ih _ _ _ (strat_cons wd (VIsDefEq_refl_l ab))
      (VIsDefEqCtx_succ df ab) nm nn rest).
Qed.

Lemma pure_strip_closed U G H m n :
  Neutral m -> Neutral n ->
  SortedEq E U [] (strat_abstract G m) (strat_abstract H n) ->
  VCtxWF E U G /\ VIsDefEqCtx E U [] G H /\ SortedEq E U G m n.
Proof.
  intros nm nn h.
  pose proof (@pure_strip_outer U (rev G) (rev H) [] [] m n I
    (VIsDefEqCtx_zero _ _ _) nm nn) as k.
  rewrite !rev_involutive, !app_nil_r in k. exact (k h).
Qed.

Lemma pure_pair_abstract U G H :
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

Lemma pure_classified_parts {U G H T S x y} :
  SortedEq E U [] (classify G T x) (classify H S y) ->
  VIsDefEqCtx E U [] G H /\ SortedEq E U G T S /\ VIsDefEq E U G x y T.
Proof.
  intros eq.
  destruct (@pure_strip_closed U (strat_predicate T :: G) (strat_predicate S :: H)
    _ _ (neu_app (vlift x) (neu_var 0)) (neu_app (vlift y) (neu_var 0)) eq)
    as [wpg [ctx [v body]]].
  inversion ctx as [|G' H' P Q u gh pq]; subst.
  pose proof (proj1 wpg) as wg.
  destruct (@pi _ _ _ _ _ _ wg (ex_intro _ u pq)) as [ts _].
  split; [exact gh|]. split; [exact ts|].
  destruct eq as [w h].
  destruct (@strat_open E U G (strat_generic T x) (strat_generic T x)
    wf pi (ex_intro _ w (VIsDefEq_refl_l h))) as [_ [r ht]].
  destruct (pure_neutral_argument p wpg body) as [_ arg].
  exact (VIsDefEqU_of_l wf inj wg
    (proj1 (@defeq_weakN_iff E inj U 1 0 G (strat_predicate T :: G)
      x y wpg (VCtxLiftN_one (strat_predicate T) G)) arg)
    (pure_predicate_witness wg ht)).
Qed.

Theorem classify_pure_heterogeneous U G H T S x y :
  VIsDefEq E U [] (classify G T x) (classify H S y) (VSort VLZero) <->
  VIsDefEqCtx E U [] G H /\ SortedEq E U G T S /\ VIsDefEq E U G x y T.
Proof.
  split; [intro eq; exact (pure_classified_parts (ex_intro _ VLZero eq))|].
  intros [gh [[v ts] xy]].
  exact (pure_pair_abstract
    (VIsDefEqCtx_succ gh (VDF_forallEDF ts (VHasType_sort E U (T :: G) VLZero I)))
    (@VDF_appDF E U (strat_predicate T :: G) (VBVar 0) (VBVar 0)
      (vlift x) (vlift y) (vlift T) (VSort VLZero)
      (VDF_bvar (VLookupZero (strat_predicate T) G))
      (VIsDefEq_weak (strat_predicate T) (VEnvWF_closed wf) xy))).
Qed.

Theorem classify_pure U G T x y :
  VIsDefEq E U [] (classify G T x) (classify G T y) (VSort VLZero) <->
  VCtxWF E U G /\ VIsDefEq E U G x y T.
Proof.
  split.
  - intro eq. destruct (pure_classified_parts (ex_intro _ VLZero eq)) as [ctx [_ h]].
    exact (conj (@VIsDefEqCtx_wf E U [] G G (VEnvWF_closed wf) I ctx) h).
  - intros [wg h]. exact (strat_abstract_prop wf wg (strat_generic_form wf wg h)).
Qed.

Lemma classify_outer G T x : exists A B, classify G T x = VForallE A B.
Proof.
  unfold classify. rewrite <- (rev_involutive G). destruct (rev G) as [|a R].
  - eexists _,_. reflexivity.
  - cbn [rev]. rewrite abstract_snoc. eexists _,_. reflexivity.
Qed.

Lemma classify_prop U G H T S x y :
  VIsDefEqU E U [] (classify G T x) (classify H S y) ->
  VIsDefEq E U [] (classify G T x) (classify H S y) (VSort VLZero).
Proof.
  intros [A eq].
  assert (sorted : VIsType E U [] (classify G T x)).
  { destruct (classify_outer G T x) as [B [C h]]. rewrite h in eq |- *.
    destruct (VHasType_forallE_inv wf (VIsDefEq_refl_l eq)) as [[u hb] [v hc]].
    eexists. exact (VHasType_forallE hb hc). }
  destruct sorted as [u h]. apply classify_pure_heterogeneous.
  exact (pure_classified_parts (ex_intro _ u (@VIsDefEqU_of_l E U [] _ _ _ wf inj I (ex_intro _ A eq) h))).
Qed.

Theorem classify_pure_untyped U G T x y :
  VIsDefEqU E U [] (classify G T x) (classify G T y) <->
  VCtxWF E U G /\ VIsDefEq E U G x y T.
Proof.
  rewrite <- classify_pure. split; [apply classify_prop|intro h; exists (VSort VLZero); exact h].
Qed.

Theorem classify_pure_mixed U G H T S x y :
  VIsDefEqU E U [] (classify G T x) (classify H S y) <->
  VIsDefEqCtx E U [] G H /\ SortedEq E U G T S /\ VIsDefEq E U G x y T.
Proof.
  rewrite <- classify_pure_heterogeneous.
  split; [apply classify_prop|intro h; exists (VSort VLZero); exact h].
Qed.

Corollary classify_pure_self U G T x :
  VHasType E U [] (classify G T x) (VSort VLZero) <->
  VCtxWF E U G /\ VHasType E U G x T.
Proof. exact (classify_pure U G T x x). Qed.
End Pure.

Print Assumptions pure_classified_parts.
Print Assumptions classify_pure_heterogeneous.
Print Assumptions classify_pure.
Print Assumptions classify_pure_untyped.
Print Assumptions classify_pure_mixed.
Print Assumptions classify_pure_self.
