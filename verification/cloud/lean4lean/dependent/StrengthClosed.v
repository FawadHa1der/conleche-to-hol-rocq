(** Closing the fourth DefEqInjectivity test down to [] and [Π X:Sort u,X].
    Every actual source judgment below is LeanPort.VIsDefEq. The auxiliary
    path connects types through finitely many conversions, at possibly
    different universes. It is never used as a new typing rule. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax Universes UniverseSoundness SemanticModel
  DeclarativeTyping TypingLemmas SubstTheory StrongTyping PatternConfluence.
From Joint Require Import StrengthReduction StratChain StratReduction.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Inductive cast_path (E : VEnv) (U : nat) (G : list VExpr) :
    VExpr -> VExpr -> Prop :=
| cast_edge : forall A B u, VIsDefEq E U G A B (VSort u) -> cast_path E U G A B
| cast_join : forall A B C,
    cast_path E U G A B -> cast_path E U G B C -> cast_path E U G A C.

Lemma cast_reverse E U G A B :
  cast_path E U G A B -> cast_path E U G B A.
Proof.
  induction 1.
  - exact (cast_edge (VDF_symm H)).
  - exact (cast_join IHcast_path2 IHcast_path1).
Qed.

Lemma cast_apply E U G A B x y :
  cast_path E U G A B -> VIsDefEq E U G x y A -> VIsDefEq E U G x y B.
Proof.
  induction 1; intro h.
  - exact (VDF_defeqDF H h).
  - exact (IHcast_path2 (IHcast_path1 h)).
Qed.

(** Only fixed domains occur here. The endpoints of the path may have
    different typing universes, and we need no agreement of those universes. *)
Definition cast_fibers (E : VEnv) : Prop :=
  forall U G A B C, VCtxWF E U G ->
    cast_path E U G (VForallE A B) (VForallE A C) ->
    cast_path E U (A :: G) B C.

Lemma cast_to_sorted E U G A B :
  VEnvWF E -> StratProbeCancellation E -> VCtxWF E U G ->
  cast_path E U G A B -> SortedEq E U G A B.
Proof.
  intros wf probe wg. induction 1.
  - exists u. exact H.
  - exact (strat_probe_trans wf probe wg IHcast_path1 IHcast_path2).
Qed.

Theorem pi_implies_cast_fibers E :
  VEnvWF E -> SortedPiCancellation E -> cast_fibers E.
Proof.
  intros wf pi U G A B C wg h.
  pose proof (cast_to_sorted wf (strat_probe_of_pi pi) wg h) as one.
  destruct (proj2 (pi _ _ _ _ _ _ wg one)) as [u body].
  exact (cast_edge body).
Qed.

Lemma peel_cast E U G x T :
  VEnvWF E -> VCtxWF E U G -> VHasTypeStrong E U G x T true ->
  exists S, VHasTypeStrong E U G x S false /\ cast_path E U G S T.
Proof.
  intro wf. revert G x T. intros G x T wg h. revert wg.
  remember true as b eqn:hb.
  induction h; try discriminate; intro wg.
  - exists A. split; [exact h|].
    destruct (VIsDefEq_isType wf wg (VHasTypeStrong_hasType h)) as [u hu].
    exact (cast_edge hu).
  - destruct (IHh3 eq_refl wg) as [S [core path]].
    exists S. split; [exact core|].
    exact (cast_join path (cast_edge (VIsDefEqStrong_defeq H0))).
Qed.

Lemma lambda_path E U G A x T :
  VEnvWF E -> VCtxWF E U G -> VHasType E U G (VLam A x) T ->
  exists B, VIsType E U G A /\ VHasType E U (A :: G) x B /\
    cast_path E U G (VForallE A B) T.
Proof.
  intros wf wg h.
  destruct (peel_cast wf wg
     (proj1 (VIsDefEqStrong_hasType' (VIsDefEq_strong wf wg h))))
    as [S [core path]].
  inversion core as [| | | |G0 A0 B0 b u v wu wv ha hb hx hp| | |]; subst.
  exists B0. split; [exists u; exact (VHasTypeStrong_hasType ha)|].
  split; [exact (VHasTypeStrong_hasType hx)|exact path].
Qed.

Lemma apply_at_fresh E U G A B x y :
  VEnvClosed E ->
  VIsDefEq E U G (VLam A x) (VLam A y) (VForallE A B) ->
  VHasType E U (A :: G) x B ->
  VHasType E U (A :: G) y B ->
  VIsDefEq E U (A :: G) x y B.
Proof.
  intros cl eq tx ty.
  pose proof (@VHasType_bvar E U (A :: G) 0 _ (VLookupZero A G)) as z.
  pose proof (@VDF_appDF E U (A :: G)
    (VLam (vlift A) (vliftN 1 1 x)) (VLam (vlift A) (vliftN 1 1 y))
    (VBVar 0) (VBVar 0) (vlift A) (vliftN 1 1 B)
    (VIsDefEq_weak A cl eq) z) as at_z.
  pose proof (@VCtxLiftN_succ 1 0 G (A :: G) A (VCtxLiftN_one A G)) as lift.
  pose proof (VDF_beta (VIsDefEq_weakN cl tx lift) z) as bx.
  pose proof (VDF_beta (VIsDefEq_weakN cl ty lift) z) as by_.
  pose proof (VDF_trans (VDF_symm bx) (VDF_trans at_z by_)) as result.
  unfold vinst0 in result. now rewrite !vinst_vliftN_bvar0 in result.
Qed.

(** Reflection of equality through a common lambda. Descent also recovers
    well-formedness of the domain, which is not available a priori when
    removing the oldest binder from a dependent telescope. *)
Theorem lambda_reflect E U G A x y :
  VEnvWF E -> cast_fibers E -> VCtxWF E U G ->
  VIsDefEqU E U G (VLam A x) (VLam A y) ->
  VCtxWF E U (A :: G) /\ VIsDefEqU E U (A :: G) x y.
Proof.
  intros wf fibers wg [T h].
  destruct (lambda_path wf wg (VIsDefEq_refl_l h)) as [B [ha [tx left]]].
  destruct (lambda_path wf wg (VIsDefEq_refl_r h)) as [C [_ [ty right]]].
  pose proof (fibers _ _ _ _ _ wg (cast_join right (cast_reverse left))) as path.
  split; [exact (conj wg ha)|]. exists B.
  exact (apply_at_fresh (VEnvWF_closed wf) (cast_apply (cast_reverse left) h)
    tx (cast_apply path ty)).
Qed.

(** List heads are newest binders. Loading them into lambdas in this
    order means no weakening or substitution inside either endpoint. *)
Fixpoint enclose (G : list VExpr) (x : VExpr) : VExpr :=
  match G with
  | [] => x
  | A :: D => enclose D (VLam A x)
  end.

Lemma enclose_closed G x :
  VCtxClosed G -> vclosedN (length G) x -> vclosed (enclose G x).
Proof.
  revert x. induction G as [|A G ih]; intros x cg cx.
  - exact cx.
  - exact (ih (VLam A x) (proj1 cg) (conj (proj2 cg) cx)).
Qed.

Lemma enclose_preserve E U D G x y :
  VCtxWF E U (G ++ D) -> VIsDefEqU E U (G ++ D) x y ->
  VIsDefEqU E U D (enclose G x) (enclose G y).
Proof.
  revert x y. induction G as [|A G ih]; intros x y wg [B h].
  - exists B. exact h.
  - destruct wg as [tail [u ha]].
    apply ih; [exact tail|]. eexists. exact (VDF_lamDF ha h).
Qed.

Lemma enclose_reflect E U D G x y :
  VEnvWF E -> cast_fibers E -> VCtxWF E U D ->
  VIsDefEqU E U D (enclose G x) (enclose G y) ->
  VCtxWF E U (G ++ D) /\ VIsDefEqU E U (G ++ D) x y.
Proof.
  intros wf fibers wd. revert x y.
  induction G as [|A G ih]; intros x y h.
  - exact (conj wd h).
  - destruct (ih (VLam A x) (VLam A y) h) as [wg hh].
    exact (lambda_reflect wf fibers wg hh).
Qed.

Definition closed_bottom_conservative (E : VEnv) : Prop :=
  forall U u x y, vlevel_wf U u -> vclosed x -> vclosed y ->
    VIsDefEqU E U [bottom_at u] x y -> VIsDefEqU E U [] x y.

(** The following test involves only *closed equalities in the empty context*.
    The sole operation whose faithfulness is tested is prefixing a constant
    lambda with the absurd domain Π X:Sort u,X. *)
Definition constant_bottom_faithful (E : VEnv) : Prop :=
  forall U u x y, vlevel_wf U u -> vclosed x -> vclosed y ->
    VIsDefEqU E U [] (VLam (bottom_at u) x) (VLam (bottom_at u) y) ->
    VIsDefEqU E U [] x y.

Lemma oldest_to_closed E :
  oldest_bottom_conservative E -> closed_bottom_conservative E.
Proof.
  intros h U u x y hu cx cy.
  exact (h U u [] x y hu I (conj I (bottom_type E U u [] hu)) cx cy).
Qed.

Lemma closed_to_oldest E :
  VEnvWF E -> cast_fibers E ->
  closed_bottom_conservative E -> oldest_bottom_conservative E.
Proof.
  intros wf fibers closed U u G x y hu cg wg cx cy eq.
  pose proof (@enclose_preserve E U [bottom_at u] G x y wg eq) as h.
  pose proof (closed U u _ _ hu (@enclose_closed G x cg cx) (@enclose_closed G y cg cy) h)
    as flat.
  destruct (@enclose_reflect E U [] G x y wf fibers I flat) as [_ result].
  now rewrite app_nil_r in result.
Qed.

Lemma closed_to_constant E :
  VEnvWF E -> cast_fibers E ->
  closed_bottom_conservative E -> constant_bottom_faithful E.
Proof.
  intros wf fibers closed U u x y hu cx cy h.
  exact (closed U u _ _ hu cx cy (proj2 (@lambda_reflect E U [] (bottom_at u) x y wf fibers I h))).
Qed.

Lemma constant_to_closed E :
  constant_bottom_faithful E -> closed_bottom_conservative E.
Proof.
  intros cancel U u x y hu cx cy [B h].
  destruct (bottom_type E U u [] hu) as [v hv].
  apply (cancel U u x y hu cx cy). eexists. exact (VDF_lamDF hv h).
Qed.

Theorem weakening_iff_constant E :
  VEnvWF E -> cast_fibers E ->
  (inverse_weakening E <-> constant_bottom_faithful E).
Proof.
  intros wf fibers. split.
  - intro rev. exact (closed_to_constant wf fibers
      (oldest_to_closed (oldest_necessary E rev))).
  - intro test. exact (oldest_sufficient E wf
      (closed_to_oldest wf fibers (constant_to_closed test))).
Qed.

Theorem injectivity_iff_constant E :
  VEnvWF E ->
  (DefEqInjectivity E <->
    SortedSortInjectivity E /\ SortedPiCancellation E /\
    SortedHeadDisjoint E /\ constant_bottom_faithful E).
Proof.
  intro wf. split.
  - intro inj.
    destruct (proj1 (strat_injectivity_iff wf) inj) as [ss [pi [apart _]]].
    split; [exact ss|]. split; [exact pi|]. split; [exact apart|].
    apply (proj1 (weakening_iff_constant wf (pi_implies_cast_fibers wf pi))).
    exact (@defeq_weakN_iff E inj).
  - intros [ss [pi [apart test]]].
    pose proof (proj2 (weakening_iff_constant wf (pi_implies_cast_fibers wf pi))
      test) as rev.
    apply (proj2 (strat_injectivity_iff wf)).
    split; [exact ss|]. split; [exact pi|]. split; [exact apart|].
    intros U n k G H x y wh step. exact (proj1 (rev U n k G H x y wh step)).
Qed.

Corollary injectivity_iff_constant_empty :
  DefEqInjectivity venv_empty <->
  SortedSortInjectivity venv_empty /\ SortedPiCancellation venv_empty /\
  SortedHeadDisjoint venv_empty /\ constant_bottom_faithful venv_empty.
Proof. exact (injectivity_iff_constant VEnvWF_empty). Qed.

Print Assumptions pi_implies_cast_fibers.
Print Assumptions lambda_reflect.
Print Assumptions weakening_iff_constant.
Print Assumptions injectivity_iff_constant.
Print Assumptions injectivity_iff_constant_empty.
