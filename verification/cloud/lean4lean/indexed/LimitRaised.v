(** Transfer selector equality along the motive level of the dependent
    recursor. In particular the single change 0 -> u+1 suffices to
    force every numerical rank, with the same family and constructors. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import GenericRank Spectrum Unbounded Numerical StratClosed
  StrengthClosed PureMoreTrace LimitDecl LimitHistory LimitTelescope LimitDependent.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma base v : Base (env v).
Proof. constructor; reflexivity. Qed.

Section Transfer.
Context {v:VLevel} (w:vlevel_wf 1 v).
Let D := env v.
Let wf := VEnvDeclsWF_to_VEnvWF (history w).
Let cl := VEnvWF_closed wf.
Let h := base v.

Lemma open_rule x t j :
  In (rule v x t j) (vid_iotas (decl v)) ->
  VHasType D 1 (ctx v) (call x t) (fibre 2 x t) ->
  VHasType D 1 (ctx v) (VBVar j) (fibre 2 x t) ->
  VIsDefEq D 1 (ctx v) (call x t) (VBVar j) (fibre 2 x t).
Proof.
  intros member lt br.
  pose proof (VIsDefEq_extra0 wf
    (@addInduct_iotas _ _ _ (rule v x t j) (added v) member)) as eq.
  pose proof (VHasType_lam (tright h) lt) as l.
  pose proof (VHasType_lam (tright h) br) as r.
  exact (apply_at_fresh cl
    (apply_at_fresh cl (apply_at_fresh cl eq (VHasType_lam (tleft h) l)
      (VHasType_lam (tleft h) r)) l r) lt br).
Qed.

Theorem transfer W u : vlevel_wf W u -> projections_equal D W u ->
  projections_equal D W (vlevel_inst [u] v).
Proof.
  intros wu eq. pose proof (Forall_cons u wu (Forall_nil _)) as sub.
  pose proof (vlevel_inst_wf_any v sub) as wt.
  apply (proj2 (projections_iff wf wt)). apply (generic_instances wf).
  pose proof (@partial D v w eq_refl) as f.
  pose proof (@open_rule (P a) (L a) 1 (or_introl eq_refl)
    (VHasType_app (VHasType_app f (tp _)) (tl h _)) (@tfirst D v)) as left.
  pose proof (@open_rule (Q a) (R a) 0 (or_intror (or_introl eq_refl))
    (VHasType_app (VHasType_app f (tq _)) (tr h _)) (@tsecond D v)) as right.
  set (z := vlevel_inst [u] v).
  set (G := generic_context z).
  pose proof (@generic_wf D W z wt) as wg.
  pose proof (VIsDefEq_weak0 G cl eq) as pq.
  pose proof (@family_type D (knowsB h) W u wu G) as tb.
  pose proof (@VHasType_const D W G nameL _ [u] (knowsL h) sub eq_refl) as l.
  pose proof (@VHasType_const D W G nameR _ [u] (knowsR h) sub eq_refl) as r.
  pose proof (VDF_appDF tb pq) as cast.
  pose proof (VDF_proofIrrel (VIsDefEq_refl_l cast) l
    (VDF_defeqDF (VDF_symm cast) r)) as lr.
  set (m := VLam (T u) (VLam (VApp (B u) (VBVar 0)) (VBVar 4))).
  assert (body : VHasType D W (VApp (B u) (VBVar 0)::T u::G) (VBVar 4) (VSort z))
    by (apply VDF_bvar; unfold G,generic_context; vlk).
  pose proof (VHasType_lam (VIsDefEq_instL sub (tdom h (generic_context v))) body) as inner.
  pose proof (VHasType_lam (@selector_type D W G u wu) inner) as mot.
  assert (redL : VIsDefEq D W G (VApp (VApp m (P u)) (L u)) (VBVar 2) (VSort z)).
  { exact (VDF_trans (VDF_appDF (VDF_beta inner (VIsDefEq_refl_l pq)) l)
      (VDF_beta (@VDF_bvar D W (lTy u::G) 3 (VSort z) ltac:(unfold G,generic_context; vlk)) l)). }
  assert (redR : VIsDefEq D W G (VApp (VApp m (Q u)) (R u)) (VBVar 2) (VSort z)).
  { exact (VDF_trans (VDF_appDF (VDF_beta inner (VIsDefEq_refl_r pq)) r)
      (VDF_beta (@VDF_bvar D W (rTy u::G) 3 (VSort z) ltac:(unfold G,generic_context; vlk)) r)). }
  assert (x : VHasType D W G (VBVar 1) (VBVar 2)) by (apply VDF_bvar; unfold G,generic_context; vlk).
  assert (y : VHasType D W G (VBVar 0) (VBVar 2)) by (apply VDF_bvar; unfold G,generic_context; vlk).
  pose proof (VCtxSubstEq_cons_explicit
    (VCtxSubstEq_nil D W G vsubst_id vsubst_id) (VIsDefEq_instL sub (tm h w)) mot) as m0.
  pose proof (VCtxSubstEq_cons_explicit m0 (VIsDefEq_instL sub (@tleft D v h))
    (VDF_defeqDF (VDF_symm redL) x)) as m1.
  pose proof (VCtxSubstEq_cons_explicit m1 (VIsDefEq_instL sub (@tright D v h))
    (VDF_defeqDF (VDF_symm redR) y)) as m2.
  pose proof (VIsDefEq_substDF wf wg m2 (VIsDefEq_instL sub f)) as rec.
  pose proof (VDF_defeqDF redL (VIsDefEq_substDF wf wg m2 (VIsDefEq_instL sub left))) as e1.
  pose proof (VDF_defeqDF redR (VIsDefEq_substDF wf wg m2 (VIsDefEq_instL sub right))) as e2.
  exact (VDF_trans (VDF_symm e1)
    (VDF_trans (VDF_defeqDF redL (VDF_appDF (VDF_appDF rec pq) lr)) e2)).
Qed.
End Transfer.

Print Assumptions base.
Print Assumptions open_rule.
Print Assumptions transfer.

Definition high := env (VLSucc a).

Lemma high_wf : VEnvWF high.
Proof. exact (VEnvDeclsWF_to_VEnvWF (@history (VLSucc a) (le_n 1))). Qed.

Theorem every_projection n : projections_equal high 0 (strat_numeral n).
Proof.
  induction n as [|n ih].
  - pose proof (strat_numeral_wf 0) as w0.
    exact (proj2 (projections_iff high_wf w0)
      (proj1 (projections_untyped_iff high_wf w0) (at_zero high_wf))).
  - exact (@transfer (VLSucc a) (le_n 1) 0 _ (strat_numeral_wf n) ih).
Qed.

Theorem every_number n : at_number high n.
Proof. exists (T (strat_numeral n)). exact (every_projection n). Qed.

Theorem high_unsafe : numerical high /\ ~ DefEqInjectivity high.
Proof.
  split; [exact (all_numerical high_wf every_number)|].
  intro inj. pose proof (proj1 (projections_exact high_wf inj (strat_numeral_wf 1))
    (every_projection 1) []) as impossible. discriminate.
Qed.

Print Assumptions high_wf.
Print Assumptions every_projection.
Print Assumptions every_number.
Print Assumptions high_unsafe.
