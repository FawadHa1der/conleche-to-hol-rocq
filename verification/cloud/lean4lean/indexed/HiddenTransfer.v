(** An upper bound on Hidden. In the rank-one selector theory
    every pair of propositions is convertible. It can therefore
    simulate the computation rule using a definition which always
    supplies the fixed field B. This is a one-way comparison. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import StratChain PullTrace Pullback PureMoreTransport
  Spectrum LowRank RankTransfer Separation Singleton HiddenDecl.
From Joint Require IndexedDelta.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition answer := VApp (VBVar 1) B.
Definition implementation U v := Build_VDefVal (recVal U v)
  (VLam (motive v) (VLam minor (VLam B answer))).
Definition delta U v := vdef_to_defeq (implementation U v).
Definition major_ctx v := [B;minor;motive v].
Definition out := VApp (VBVar 2) (VBVar 0).
Definition apply_rec U := VApp (VApp (VApp (VConst F (vlevel_params U))
  (VBVar 2)) (VBVar 1)) (VBVar 0).

Section Computation.
Context {E:VEnv} {U:nat} {v:VLevel} (h : Base E) (w : vlevel_wf U v).

(** Even without the selector equation the definition has the
    correct type, by irrelevance of B's proofs. *)
Lemma answer_typed : VHasType E U (major_ctx v) answer out.
Proof.
  assert (m : VHasType E U (major_ctx v) (VBVar 2) (motive v))
    by (apply VDF_bvar; unfold major_ctx; vlk).
  assert (k : VHasType E U (major_ctx v) (VBVar 1) (VForallE prop (fiber 3)))
    by (apply VDF_bvar; unfold major_ctx; vlk).
  pose proof (@tb E U h (major_ctx v)) as b.
  pose proof (VHasType_app (tc h _) b) as c.
  pose proof (@VDF_bvar E U _ _ _ (VLookupZero B [minor;motive v])) as t.
  exact (VDF_defeqDF (VDF_appDF m (VDF_proofIrrel b c t)) (VHasType_app k b)).
Qed.

Lemma implementation_wf : VDefValWF E (implementation U v).
Proof.
  exact (VHasType_lam (tm h w [])
    (VHasType_lam (tminor h) (VHasType_lam (tb h _) answer_typed))).
Qed.

Lemma applied_answer :
  VEnvWF E -> Derivable E (delta U v) ->
  VIsDefEq E U (major_ctx v) (apply_rec U) answer out.
Proof.
  intros wf eq. pose proof (VEnvWF_closed wf) as cl.
  pose proof (VIsDefEq_refl_l eq) as f.
  pose proof (IndexedDelta.fresh_app cl f) as f1.
  pose proof (IndexedDelta.fresh_app cl f1) as f2.
  pose proof (@tminor E U v h) as a.
  pose proof (@tb E U h [minor;motive v]) as b.
  pose proof (VHasType_lam b answer_typed) as y.
  pose proof (proj1 (IndexedDelta.under_eta cl (tm h w []) f
    (VHasType_lam a y)) eq) as e1.
  pose proof (proj1 (IndexedDelta.under_eta cl a f1 y) e1) as e2.
  exact (proj1 (IndexedDelta.under_eta cl b f2 answer_typed) e2).
Qed.

Lemma constructor_answer :
  VEnvWF E -> Derivable E (delta U v) ->
  VIsDefEq E U (ctx v) (call U) answer (fiber 2).
Proof.
  intros wf eq. pose proof (VEnvWF_closed wf) as cl.
  pose proof (VIsDefEq_weakN cl (applied_answer wf eq)
    (VCtxLiftN_succ B (VCtxLiftN_one prop [minor;motive v]))) as x.
  pose proof (@VDF_bvar E U _ _ _ (VLookupZero prop [minor;motive v])) as p.
  exact (VIsDefEq_inst0 cl x (VHasType_app (tc h _) p)).
Qed.

Lemma simulate_rule : VEnvWF E -> at_number E 1 -> Derivable E (delta U v) ->
  Derivable E (rule U v).
Proof.
  intros wf one eq.
  pose proof (@VDF_bvar E U _ _ _ (VLookupZero prop [minor;motive v])) as p.
  assert (wg : VCtxWF E U (ctx v)).
  { exact (strat_cons (strat_cons (@strat_cons E U [] _ _ I (tm h w [])) (tminor h))
      (VHasType_sort E U _ VLZero I)). }
  pose proof (@numeric_erasure E 1 U wf one _ prop _ _ wg
    (VHasType_sort E U _ VLZero I) p (tb h _)) as same.
  assert (k : VHasType E U (ctx v) (VBVar 1) (VForallE prop (fiber 3)))
    by (apply VDF_bvar; unfold ctx; vlk).
  pose proof (VDF_trans (constructor_answer wf eq) (VDF_symm (VDF_appDF k same))) as e.
  exact (VDF_lamDF (tm h w []) (VDF_lamDF (tminor h)
    (VDF_lamDF (VHasType_sort E U _ VLZero I) e))).
Qed.
End Computation.

(** Two typings of a common term must be unfolded with a single
    substitution before applying rank uniqueness. *)
Lemma rank_definition E F dv :
  VEnvWF E -> VDefValWF E dv ->
  venv_add_const E (vdv_name dv) (vdv_to_constant dv) = Some F ->
  RankUnique E -> RankUnique (venv_add_defeq F (vdef_to_defeq dv)).
Proof.
  intros wf ty add uniq U G A u v wg x y.
  exact (uniq _ _ _ _ _ (ad_forward_ctx wf ty add wg)
    (ad_forward wf ty add x) (ad_forward wf ty add y)).
Qed.

Local Definition extend (E : VEnv) (cv : VConstVal) :=
  Build_VEnv (fun n => if name_eqb n (vcv_name cv) then Some (vcv_const cv)
                       else venv_constants E n) (venv_defeqs E).

Theorem transfer E U v :
  vlevel_wf U v -> venv_add_induct venv_empty (decl U v) = Some E ->
  RankUnique E /\ Pull E selector_env.
Proof.
  intros w add.
  set (M := extend selector_env bVal).
  set (N := extend M cVal).
  set (P := extend N (recVal U v)).
  set (D := venv_add_defeq P (delta U v)).
  assert (a : venv_add_const selector_env owner bSig = Some M) by reflexivity.
  assert (b : venv_add_const M maker cSig = Some N) by reflexivity.
  assert (c : venv_add_const N (vdv_name (implementation U v))
      (vdv_to_constant (implementation U v)) = Some P) by reflexivity.
  assert (ta : VConstantWF selector_env bSig).
  { split; [eexists; apply VHasType_sort; exact I|exact I]. }
  assert (tb : VConstantWF M cSig).
  { split; [|cbn; tauto]. eexists.
    exact (VHasType_forallE (VHasType_sort M 0 [] VLZero I)
      (@VHasType_const M 0 [prop] owner bSig [] eq_refl (Forall_nil _) eq_refl)). }
  assert (h : Base N) by (constructor; reflexivity).
  pose proof (implementation_wf h w) as tc.
  pose proof (@VEnvWF_add_const _ _ _ _ selector_wf ta a) as wm.
  pose proof (@VEnvWF_add_const _ _ _ _ wm tb b) as wn.
  destruct (VDeclWF_wf wn (VDeclWF_def tc c)) as [wd nd].
  pose proof (venv_ordered_trans (venv_add_const_ordered _ _ _ a)
    (venv_ordered_trans (venv_add_const_ordered _ _ _ b) nd)) as sd.
  assert (one : at_number D 1).
  { destruct selector_one as [A eq]. exists A. exact (VEnvOrdered_preserve_VIsDefEq sd eq). }
  assert (incl : IncludedTheory E D).
  { apply theory_inclusion; [exact wd| |].
    - cbn in add. inversion add; subst E. intros n ci k. exact k.
    - cbn in add. inversion add; subst E. intros d [->|[]].
      exact (@simulate_rule D U v ltac:(constructor; reflexivity) w wd one
        (@VIsDefEq_extra0 D (delta U v) wd (or_introl eq_refl))). }
  split.
  - exact (rank_included incl (@rank_definition N P _ wn tc c
      (@rank_constant M maker cSig N wm tb b
        (@rank_constant selector_env owner bSig M selector_wf ta a rank_selector)))).
  - assert (pull : Pull D selector_env).
    { exact (pull_compose (@pull_definition N _ P wn tc c)
        (pull_compose (@pull_constant M maker cSig N wm tb b)
          (@pull_constant selector_env owner bSig M selector_wf ta a))). }
    intros W G x y T wg eq. exact (pull _ _ _ _ _ (theory_context incl wg)
      (incl _ _ _ _ _ eq)).
Qed.

Print Assumptions answer_typed.
Print Assumptions implementation_wf.
Print Assumptions applied_answer.
Print Assumptions constructor_answer.
Print Assumptions simulate_rule.
Print Assumptions rank_definition.
Print Assumptions transfer.
