(** Transfer at simultaneous instantiations of the two level expressions. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import GenericRank Spectrum Unbounded Numerical StratClosed
  StrengthClosed PureMoreTrace LimitDecl LimitHistory LimitTelescope LimitDependent MultiDecl FlexDecl SharedDecl.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Transfer.
Context {D:VEnv} {n:name} {q v:VLevel} {d:nat} (wf:VEnvWF D) (h:Base D)
  (wq:vlevel_wf (S d) q) (w:vlevel_wf (S d) v)
  (k:venv_constants D n = Some (vcv_const (spec n d q v)))
  (rules:forall df, In df (pair n d q v) -> venv_defeqs D df).
Let cl := VEnvWF_closed wf.

Lemma open_rule x t j :
  In (equation n d q v x t j) (pair n d q v) ->
  VHasType D (S d) (ctx q v) (branch n d x t) (fibre 2 x t) ->
  VHasType D (S d) (ctx q v) (VBVar j) (fibre 2 x t) ->
  VIsDefEq D (S d) (ctx q v) (branch n d x t) (VBVar j) (fibre 2 x t).
Proof.
  intros member lt br.
  pose proof (VIsDefEq_extra0 wf
    (rules member)) as eq.
  pose proof (VHasType_lam (tright h wq) lt) as l.
  pose proof (VHasType_lam (tright h wq) br) as r.
  exact (apply_at_fresh cl
    (apply_at_fresh cl (apply_at_fresh cl eq (VHasType_lam (tleft h wq) l)
      (VHasType_lam (tleft h wq) r)) l r) lt br).
Qed.

Theorem transfer W us : Forall (vlevel_wf W) us ->
  projections_equal D W (vlevel_inst us q) -> projections_equal D W (vlevel_inst us v).
Proof.
  intros sub eq. set (u := vlevel_inst us q) in *.
  pose proof (vlevel_inst_wf_any q sub) as wu.
  fold u in wu.
  pose proof (Forall_cons u wu (Forall_nil _)) as single.
  pose proof (vlevel_inst_wf_any v sub) as wt.
  apply (proj2 (projections_iff wf wt)). apply (generic_instances wf).
  pose proof (@partial D q v d wq w n k) as f.
  pose proof (@open_rule (P q) (L q) 1 (or_introl eq_refl)
    (VHasType_app (VHasType_app f (tp wq _)) (tl h wq _)) (@tfirst D q v d)) as left.
  pose proof (@open_rule (Q q) (R q) 0 (or_intror (or_introl eq_refl))
    (VHasType_app (VHasType_app f (tq wq _)) (tr h wq _)) (@tsecond D q v d)) as right.
  set (z := vlevel_inst us v).
  set (G := generic_context z).
  pose proof (@generic_wf D W z wt) as wg.
  pose proof (VIsDefEq_weak0 G cl eq) as pq.
  pose proof (@family_type D (knowsB h) W u wu G) as tb.
  pose proof (@VHasType_const D W G nameL _ [u] (knowsL h) single eq_refl) as l.
  pose proof (@VHasType_const D W G nameR _ [u] (knowsR h) single eq_refl) as r.
  pose proof (VDF_appDF tb pq) as cast.
  pose proof (VDF_proofIrrel (VIsDefEq_refl_l cast) l
    (VDF_defeqDF (VDF_symm cast) r)) as lr.
  set (m := VLam (T u) (VLam (VApp (B u) (VBVar 0)) (VBVar 4))).
  assert (body : VHasType D W (VApp (B u) (VBVar 0)::T u::G) (VBVar 4) (VSort z))
    by (apply VDF_bvar; unfold G,generic_context; vlk).
  pose proof (VHasType_lam (VIsDefEq_instL sub (tdom h wq (generic_context v))) body) as inner.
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
    (VCtxSubstEq_nil D W G vsubst_id vsubst_id) (VIsDefEq_instL sub (tm h wq w)) mot) as m0.
  pose proof (VCtxSubstEq_cons_explicit m0 (VIsDefEq_instL sub (@tleft D q v d h wq))
    (VDF_defeqDF (VDF_symm redL) x)) as m1.
  pose proof (VCtxSubstEq_cons_explicit m1 (VIsDefEq_instL sub (@tright D q v d h wq))
    (VDF_defeqDF (VDF_symm redR) y)) as m2.
  pose proof (VIsDefEq_substDF wf wg m2 (VIsDefEq_instL sub f)) as rec.
  pose proof (VDF_defeqDF redL (VIsDefEq_substDF wf wg m2 (VIsDefEq_instL sub left))) as e1.
  pose proof (VDF_defeqDF redR (VIsDefEq_substDF wf wg m2 (VIsDefEq_instL sub right))) as e2.
  exact (VDF_trans (VDF_symm e1)
    (VDF_trans (VDF_defeqDF redL (VDF_appDF (VDF_appDF rec pq) lr)) e2)).
Qed.
End Transfer.

Theorem activate J K rs n v W us :
  valid J K rs -> In (n,v) rs -> Forall (vlevel_wf W) us ->
  equal_selectors (world J K rs) W (vlevel_inst us (J n)) ->
  equal_selectors (world J K rs) W (vlevel_inst us v).
Proof.
  intros ok mem ws eq.
  pose proof (VEnvDeclsWF_to_VEnvWF (trace ok)) as wf.
  pose proof (vlevel_inst_wf_any (J n) ws) as w.
  pose proof (proj2 (projections_iff wf w) (proj1 (projections_untyped_iff wf w) eq)) as pq.
  destruct (proj2 ok n v mem) as [wr wv].
  eexists. exact (@transfer _ n (J n) v (K n) wf (base ok) wr wv
    (known ok mem) (fun _ => installed_pair ok mem) W us ws pq).
Qed.

Print Assumptions open_rule.
Print Assumptions transfer.
Print Assumptions activate.
