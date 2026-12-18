(** Exact criterion for the dependent eliminator on a two-proof
    proposition. Even allowing elimination into Sort 1 suffices to
    contradict product cancellation together with head separation. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import ProofBranches Elimination StratChain StratClosed
  PureMoreTrace.
Import ListNotations Branches Elim.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma all_branches {E U v} :
  Base E -> VEnvWF E -> vlevel_wf U v ->
  VIsDefEq E U (ctx v) (VBVar 1) (VBVar 0) (family 2 L) ->
  forall D T x y, VCtxWF E U D -> VHasType E U D T (VSort v) ->
    VHasType E U D x T -> VHasType E U D y T -> VIsDefEq E U D x y T.
Proof.
  intros h wf wv branch D T x y wg ty a b.
  pose proof (VEnvWF_closed wf) as cl.
  set (p := VLam B (vlift T)).
  assert (tp : VHasType E U D p (motive v)).
  { exact (VHasType_lam (tb h _) (VIsDefEq_weak B cl ty)). }
  assert (reduce : forall z, VHasType E U D z B ->
      VIsDefEq E U D (VApp p z) T (VSort v)).
  { intros z t. pose proof (VDF_beta (VIsDefEq_weak B cl ty) t) as r.
    rewrite vinst0_vlift in r. exact r. }
  pose proof (reduce L (tl h _)) as l.
  pose proof (reduce R (tr h _)) as r.
  pose proof (VCtxSubstEq_cons_explicit
    (VCtxSubstEq_nil E U D vsubst_id vsubst_id) (tm h wv []) tp) as m.
  pose proof (VCtxSubstEq_cons_explicit m (tleft h) (VDF_defeqDF (VDF_symm l) a)) as m1.
  pose proof (VCtxSubstEq_cons_explicit m1 (tright h) (VDF_defeqDF (VDF_symm r) b)) as m2.
  exact (VDF_defeqDF l (VIsDefEq_substDF wf wg m2 branch)).
Qed.

(** The common codomain variable keeps the product at an arbitrary
    prescribed level, including zero, since imax(1,n) = n. *)
Lemma any_rank_separates {E U w v} :
  VEnvWF E -> DefEqInjectivity E ->
  vlevel_wf U w -> vlevel_wf U v -> vlevel_equiv (VLSucc w) v ->
  (forall D T x y, VCtxWF E U D -> VHasType E U D T (VSort v) ->
    VHasType E U D x T -> VHasType E U D y T -> VIsDefEq E U D x y T) -> False.
Proof.
  intros wf inj ww wv ev every.
  set (D := [VSort w]).
  assert (wd : VCtxWF E U D) by
    (split; [exact I|exists (VLSucc w); exact (VHasType_sort E U [] w ww)]).
  pose proof (@VDF_sortDF E U D (VLSucc w) v ww wv ev) as cast.
  pose proof (VDF_defeqDF cast (VHasType_sort E U D w ww)) as tw.
  assert (make : forall A, VHasType E U D A (VSort (VLSucc VLZero)) ->
    VHasType E U D (VForallE A (VBVar 1)) (VSort w)).
  { intros A t.
    refine (VDF_defeqDF
      (@VDF_sortDF E U D (VLIMax (VLSucc VLZero) w) w (conj I ww) ww _) _).
    - intro ls. cbn. unfold vlevel_imax_nat. destruct (vlevel_eval ls w); reflexivity.
    - eapply VDF_forallEDF; [exact t|apply VDF_bvar; unfold D; vlk]. }
  pose proof (VHasType_sort E U D VLZero I) as z.
  pose proof (VHasType_forallE z (VHasType_sort E U (VSort VLZero :: D) VLZero I)) as p.
  pose proof (VDF_defeqDF
    (@VDF_sortDF E U D (VLIMax (VLSucc VLZero) (VLSucc VLZero))
      (VLSucc VLZero) (conj I I) I (fun _ => eq_refl)) p) as pp.
  pose proof (every D _ _ _ wd tw (make _ z) (make _ pp)) as eq.
  destruct (VIsDefEqU_forallE_inv wf inj wd (ex_intro _ _ eq)) as [[s clash] _].
  exact (defeq_sort_forallE_inv inj wd (ex_intro _ _ clash)).
Qed.

Theorem elimination_exact {E U v} :
  vlevel_wf U v -> venv_add_induct venv_empty (decl U v) = Some E ->
  (DefEqInjectivity E <-> vlevel_equiv v VLZero).
Proof.
  intros wv add. split; [|intro h;exact (prop_safe wv h add)].
  intros inj ls.
  pose proof (VEnvDeclsWF_to_VEnvWF (step wv add)) as wf.
  destruct (vlevel_eval ls v) as [|n] eqn:a; [reflexivity|exfalso].
  pose proof (strat_subst_wf ls) as ok.
  pose proof (strat_subst_eval ls v) as same. rewrite a in same.
  pose proof (VIsDefEq_instL ok (branches wv add)) as br.
  pose proof (vlevel_inst_wf_any v ok) as wl.
  exact (any_rank_separates wf inj (strat_numeral_wf n) wl
    (vlevel_equiv_symm same)
    (all_branches (proj1 (signature add)) wf wl br)).
Qed.

Theorem elimination_family U v :
  vlevel_wf U v ->
  exists E, VEnvDeclsWF [VDInduct (decl U v)] E /\
    (DefEqInjectivity E <-> vlevel_equiv v VLZero).
Proof.
  intro wv. destruct (exists_addInduct (declaration_wf wv)) as [E add].
  exists E. exact (conj (step wv add) (elimination_exact wv add)).
Qed.

Corollary small_elimination :
  exists E, VEnvDeclsWF [VDInduct (decl 0 VLZero)] E /\ DefEqInjectivity E.
Proof.
  destruct (@elimination_family 0 VLZero I) as [E [tr h]].
  exists E. exact (conj tr (proj2 h (vlevel_equiv_refl _))).
Qed.

Corollary first_large_elimination :
  exists E, VEnvDeclsWF [VDInduct (decl 0 (VLSucc VLZero))] E /\ ~ DefEqInjectivity E.
Proof.
  destruct (@elimination_family 0 (VLSucc VLZero) I) as [E [tr h]].
  exists E. split; [exact tr|intro k]. pose proof (proj1 h k []) as clash. discriminate.
Qed.

Print Assumptions all_branches.
Print Assumptions any_rank_separates.
Print Assumptions elimination_exact.
Print Assumptions elimination_family.
Print Assumptions small_elimination.
Print Assumptions first_large_elimination.
