(** Every positive instance of the target lets the minor premise
    return its hidden proposition. A dummy argument adjusts the
    universe without requiring cumulativity. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import StratChain StratGeneric StratPositive StratClosed
  StrengthClosed EliminationWitness ErasedRank Arrows Reduction WeakHead
  Universal GenericProgram HiddenDecl.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition same_props E :=
  forall W G P Q, VCtxWF E W G -> VHasType E W G P prop ->
    VHasType E W G Q prop -> VIsDefEq E W G P Q prop.

Definition applied r := VApp (VApp (VApp r (VBVar 2)) (VBVar 1)) (VApp C (VBVar 0)).

Lemma iota E U v : vlevel_wf U v ->
  venv_add_induct venv_empty (decl U v) = Some E ->
  VIsDefEq E U (ctx v) (call U) result (fiber 2).
Proof.
  intros w add. destruct (signature add) as [h k].
  pose proof (VEnvDeclsWF_to_VEnvWF (step w add)) as wf.
  pose proof (VEnvWF_closed wf) as cl.
  pose proof (VIsDefEq_extra0 wf
    (@addInduct_iotas _ _ _ (rule U v) add (or_introl eq_refl))) as eq.
  pose proof (tcall h w k) as l. pose proof (@tresult E U v) as r.
  pose proof (VHasType_lam (VHasType_sort E U [minor;motive v] VLZero I) l) as a.
  pose proof (VHasType_lam (VHasType_sort E U [minor;motive v] VLZero I) r) as b.
  exact (apply_at_fresh cl (apply_at_fresh cl (apply_at_fresh cl eq
    (VHasType_lam (tminor h) a) (VHasType_lam (tminor h) b)) a b) l r).
Qed.

Definition space d := VForallE (VSort d) prop.
Definition pred d := VLam B (space d).
Definition reveal d := VLam prop (VLam (VSort d) (VBVar 1)).
Definition project d r := VApp (VApp r (pred d)) (reveal d).

Section Recover.
Context {E : VEnv} {W : nat} {v d : VLevel} {us : list VLevel}
  (wf : VEnvWF E) (h : Base E) (wv : vlevel_wf W v) (wd : vlevel_wf W d)
  (same : vlevel_equiv v (VLSucc d))
  (tr : VHasType E W [] (VConst F us) (recTy v))
  (rule : VIsDefEq E W (ctx v) (applied (VConst F us)) result (fiber 2)).
Let r := VConst F us.

Lemma tspace G : VHasType E W G (space d) (VSort v).
Proof.
  eapply VDF_defeqDF; [|exact (VHasType_forallE (VHasType_sort E W G d wd)
    (VHasType_sort E W _ VLZero I))].
  apply VDF_sortDF; [split; [exact wd|exact I]|exact wv|].
  intro ls. rewrite same. cbn. lia.
Qed.

Lemma at_pred G x : VHasType E W G x B ->
  VIsDefEq E W G (VApp (pred d) x) (space d) (VSort v).
Proof. intro t. exact (VDF_beta (tspace _) t). Qed.

Lemma treveal G : VHasType E W G (reveal d)
  (VForallE prop (VApp (pred d) (VApp C (VBVar 0)))).
Proof.
  pose proof (@VDF_bvar E W _ _ _ (VLookupZero prop G)) as p.
  pose proof (at_pred (VHasType_app (tc h _) p)) as eq.
  exact (VHasType_lam (VHasType_sort E W G VLZero I)
    (VDF_defeqDF (VDF_symm eq) (VHasType_lam (VHasType_sort E W _ d wd)
      (@VDF_bvar E W _ _ _ (VLookupSucc (VSort d) (VLookupZero prop G)))))).
Qed.

Lemma tproject G : VHasType E W G (project d r)
  (VForallE B (VApp (pred d) (VBVar 0))).
Proof.
  exact (VHasType_app (VHasType_app (VHasType_weak0 G (VEnvWF_closed wf) tr)
    (VHasType_lam (tb h _) (tspace _))) (treveal G)).
Qed.

Lemma recover G P : VCtxWF E W G -> VHasType E W G P prop ->
  VIsDefEq E W G (VApp (project d r) (VApp C P)) (VLam (VSort d) (vlift P)) (space d).
Proof.
  intros wg p.
  pose proof (VCtxSubstEq_cons_explicit (VCtxSubstEq_nil E W G vsubst_id vsubst_id)
    (tm h wv []) (VHasType_lam (tb h _) (tspace _))) as m.
  pose proof (VCtxSubstEq_cons_explicit m (tminor h) (treveal G)) as k.
  pose proof (VCtxSubstEq_cons_explicit k (VHasType_sort E W _ VLZero I) p) as s.
  pose proof (VIsDefEq_substDF wf wg s rule) as i.
  pose proof (at_pred (VHasType_app (tc h _) p)) as eq.
  exact (VDF_trans (VDF_defeqDF eq i) (VDF_beta
    (VHasType_lam (VHasType_sort E W _ d wd)
      (@VDF_bvar E W _ _ _ (VLookupSucc (VSort d) (VLookupZero prop G)))) p)).
Qed.

Lemma recover_pair G P Q x :
  VCtxWF E W G -> VHasType E W G P prop -> VHasType E W G Q prop ->
  VHasType E W G x (VSort d) -> VIsDefEq E W G P Q prop.
Proof.
  intros wg p q a. pose proof (VHasType_app (tc h _) p) as cp.
  pose proof (VHasType_app (tc h _) q) as cq.
  pose proof (VDF_appDF (tproject G) (VDF_proofIrrel (tb h _) cp cq)) as same_call.
  cbn [vinst0 vinst vinstVar Nat.ltb Nat.leb Nat.eqb] in same_call.
  rewrite vliftN_zero in same_call.
  pose proof (VDF_trans (VDF_symm (recover wg p))
    (VDF_trans (VDF_defeqDF (at_pred cp) same_call) (recover wg q))) as functions.
  pose proof (VEnvWF_closed wf) as cl.
  pose proof (VDF_trans (VDF_symm (VDF_beta (VIsDefEq_weak (VSort d) cl p) a))
    (VDF_trans (VDF_appDF functions a) (VDF_beta (VIsDefEq_weak (VSort d) cl q) a))) as eq.
  now rewrite !vinst0_vlift in eq.
Qed.
End Recover.

Theorem unsafe_props E U v :
  vlevel_wf U v -> venv_add_induct venv_empty (decl U v) = Some E ->
  safe_target U v = false -> same_props E.
Proof.
  intros w add bad W G P Q wg p q.
  pose proof (VEnvDeclsWF_to_VEnvWF (step w add)) as wf.
  destruct (signature add) as [h k].
  set (ls := repeat 1 U). unfold safe_target in bad.
  pose proof (strat_subst_eval ls v) as eq.
  destruct (vlevel_eval ls v) as [|n] eqn:a.
  - unfold ls in a. rewrite a in bad. discriminate.
  - assert (ok : Forall (vlevel_wf W) (map strat_numeral ls)).
    { eapply Forall_impl; [|exact (strat_subst_wf ls)].
      intros u. apply vlevel_wf_mono, Nat.le_0_l. }
    pose proof (@vlevel_wf_mono 0 W _ (Nat.le_0_l W) (strat_numeral_wf n)) as wd.
    assert (point : exists x, VHasType E W G x (VSort (strat_numeral n))).
    { destruct n as [|n]; eexists; [apply strat_bottom_typed|exact (VHasType_sort E W G (strat_numeral n) wd)]. }
    destruct point as [x tx].
    exact (recover_pair wf h (vlevel_inst_wf_any v ok) wd eq
      (VHasType_instL ok (VHasType_const0 wf k))
      (VIsDefEq_instL ok (iota w add)) wg p q tx).
Qed.

Theorem unsafe_programs E U v :
  vlevel_wf U v -> venv_add_induct venv_empty (decl U v) = Some E ->
  safe_target U v = false -> universal_programs E.
Proof.
  intros w add bad. apply paths_universal.
  intros W G P Q wg p q. exact (cast_edge (unsafe_props w add bad wg p q)).
Qed.

Theorem injectivity_exact E U v :
  vlevel_wf U v -> venv_add_induct venv_empty (decl U v) = Some E ->
  (DefEqInjectivity E <-> safe_target U v = true).
Proof.
  intros w add. split.
  - intro inj. destruct (safe_target U v) eqn:h; [reflexivity|]. exfalso.
    exact (@witness_forbidden E 0 (VEnvDeclsWF_to_VEnvWF (step w add)) inj
      (@unsafe_programs E U v w add h 0 [] identity strat_bottom I (le_n 1)
        (strat_bottom_typed E 0 []))).
  - intro h. unfold safe_target in h. exact (prop_safe w (strat_rank_zero w
      (proj1 (Nat.eqb_eq _ _) h)) add).
Qed.

Theorem programs_exact E U v :
  vlevel_wf U v -> venv_add_induct venv_empty (decl U v) = Some E ->
  (universal_programs E <-> safe_target U v = false).
Proof.
  intros w add. split; [|exact (unsafe_programs w add)].
  intro all. destruct (safe_target U v) eqn:h; [|reflexivity]. exfalso.
  exact (@witness_forbidden E 0 (VEnvDeclsWF_to_VEnvWF (step w add))
    (proj2 (injectivity_exact w add) h)
    (all 0 [] identity strat_bottom I (le_n 1) (strat_bottom_typed E 0 []))).
Qed.

Print Assumptions iota.
Print Assumptions tspace.
Print Assumptions at_pred.
Print Assumptions treveal.
Print Assumptions tproject.
Print Assumptions recover.
Print Assumptions recover_pair.
Print Assumptions unsafe_props.
Print Assumptions unsafe_programs.
Print Assumptions injectivity_exact.
Print Assumptions programs_exact.
