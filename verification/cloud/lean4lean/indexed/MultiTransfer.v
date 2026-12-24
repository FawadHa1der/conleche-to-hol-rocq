(** A transfer in any well-formed host supporting the named recursor.
    Other recursors and their rules can remain installed. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import GenericRank Spectrum Unbounded Numerical StratClosed
  StrengthClosed PureMoreTrace LimitDecl LimitHistory LimitTelescope LimitDependent MultiDecl.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Transfer.
Context {D:VEnv} {n:name} {v:VLevel} (wf:VEnvWF D) (h:Base D)
  (w:vlevel_wf 1 v)
  (k:venv_constants D n = Some (vcv_const (recVal v)))
  (rules:forall df, In df (equations (n,v)) -> venv_defeqs D df).
Let cl := VEnvWF_closed wf.

Lemma open_rule x t j :
  In (equation n v x t j) (equations (n,v)) ->
  VHasType D 1 (ctx v) (branch n x t) (fibre 2 x t) ->
  VHasType D 1 (ctx v) (VBVar j) (fibre 2 x t) ->
  VIsDefEq D 1 (ctx v) (branch n x t) (VBVar j) (fibre 2 x t).
Proof.
  intros member lt br.
  pose proof (VIsDefEq_extra0 wf
    (rules member)) as eq.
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
  pose proof (@partial_named D n v w k) as f.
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

Lemma installed_pair rs n v df : valid rs -> In (n,v) rs ->
  In df (equations (n,v)) -> venv_defeqs (world rs) df.
Proof.
  intros ok m d. apply (addInduct_iotas (installed ok)).
  apply in_flat_map. exists (n,v). now split.
Qed.

Lemma step rs n v j : valid rs -> In (n,v) rs ->
  at_number (world rs) j -> at_number (world rs) (vlevel_eval [j] v).
Proof.
  intros ok m hj. pose proof (strat_numeral_wf j) as w.
  pose proof (VEnvDeclsWF_to_VEnvWF (trace ok)) as wf.
  pose proof (proj2 (projections_iff wf w)
    (proj1 (projections_untyped_iff wf w) hj)) as p.
  pose proof (@transfer (world rs) n v wf (base ok) (level_ok ok m) (known ok m)
    (fun _ => installed_pair ok m) 0 _ w p) as q.
  pose proof (vlevel_inst_wf_any v (Forall_cons _ w (Forall_nil _))) as wt.
  assert (s : equal_selectors (world rs) 0 (vlevel_inst [strat_numeral j] v))
    by (eexists; exact q).
  pose proof (proj1 (selector_spectrum wf wt) s) as out.
  assert (c : ceiling (vlevel_inst [strat_numeral j] v) = Some (vlevel_eval [j] v))
    by (apply ceiling_some; exact (strat_subst_eval [j] v)).
  now rewrite c in out.
Qed.

Print Assumptions open_rule.
Print Assumptions transfer.
Print Assumptions installed_pair.
Print Assumptions step.
