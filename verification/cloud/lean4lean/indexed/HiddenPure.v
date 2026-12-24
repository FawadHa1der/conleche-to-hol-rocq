(** Exact strength on judgments without constants. Interpret the
    hidden family by a fixed inhabited proposition and the recursor
    by a closed function supplying that proposition to the minor.
    Only the computation rule uses any special property of the
    destination theory. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import StratChain StratPositive ErasedRank Interpret Conservative
  PropSelectors Singleton HiddenDecl HiddenCollapse.
From Joint Require HiddenGraph.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Module Erase.
Definition ctor := VLam prop Closed.point.
Definition fibre i p := VApp (VBVar i) (VApp ctor p).
Definition premise i := VForallE prop (fibre i (VBVar 0)).
Definition elim v := VLam (Closed.motive v) (VLam (premise 1)
  (VLam Closed.top (VApp (VBVar 1) Closed.top))).
Definition images v c :=
  if name_eqb c HiddenDecl.F then elim v else
  if name_eqb c maker then ctor else Closed.top.

Lemma closed v c : vclosed (images v c).
Proof.
  unfold images. destruct (name_eqb c HiddenDecl.F), (name_eqb c maker);
    cbn; repeat split; lia.
Qed.

Section Typing.
Context {F:VEnv} {U:nat}.

Lemma ctor_wf G : VHasType F U G ctor (VForallE prop Closed.top).
Proof. exact (VHasType_lam (VHasType_sort F U G VLZero I) (Closed.point_wf F U _)). Qed.

Lemma motive_wf v G : vlevel_wf U v ->
  VHasType F U G (Closed.motive v) (VSort (VLIMax VLZero (VLSucc v))).
Proof.
  intro w. exact (VHasType_forallE (Closed.top_wf F U G) (VHasType_sort F U _ v w)).
Qed.

Lemma premise_wf v G :
  VHasType F U (Closed.motive v :: G) (premise 1) (VSort (VLIMax (VLSucc VLZero) v)).
Proof.
  assert (m : VHasType F U (prop :: Closed.motive v :: G) (VBVar 1) (Closed.motive v))
    by (apply VDF_bvar; vlk).
  pose proof (@VDF_bvar F U _ _ _ (VLookupZero prop (Closed.motive v :: G))) as p.
  exact (VHasType_forallE (VHasType_sort F U _ VLZero I)
    (VHasType_app m (VHasType_app (ctor_wf _) p))).
Qed.

Lemma supply G v i j t :
  VLookup G i (Closed.motive v) -> VLookup G j (premise (S i)) ->
  VHasType F U G t Closed.top ->
  VHasType F U G (VApp (VBVar j) Closed.top) (VApp (VBVar i) t).
Proof.
  intros m f ht. pose proof (Closed.top_wf F U G) as a.
  exact (VDF_defeqDF (VDF_appDF (VDF_bvar m)
    (VDF_proofIrrel a (VHasType_app (ctor_wf _) a) ht)) (VHasType_app (VDF_bvar f) a)).
Qed.

Lemma elim_body v G : VHasType F U (Closed.motive v :: G)
  (VLam (premise 1) (VLam Closed.top (VApp (VBVar 1) Closed.top)))
  (VForallE (premise 1) (VForallE Closed.top (VApp (VBVar 2) (VBVar 0)))).
Proof.
  refine (VHasType_lam (premise_wf v G) (VHasType_lam (Closed.top_wf F U _) _)).
  apply (supply (v:=v)); [vlk|vlk|apply VDF_bvar; vlk].
Qed.

Lemma elim_wf v : vlevel_wf U v ->
  VHasType F U [] (elim v) (interpret (images v) (recTy v)).
Proof. intro w. exact (VHasType_lam (motive_wf [] w) (elim_body v [])). Qed.

Definition ctx v := [prop;premise 1;Closed.motive v].
Definition lhs v := VApp (VApp (VApp (elim v) (VBVar 2)) (VBVar 1)) (VApp ctor (VBVar 0)).
Definition ty := fibre 2 (VBVar 0).

(** First expose the supplied field by three ordinary beta steps. *)
Lemma compute v :
  VIsDefEq F U (ctx v) (lhs v) (VApp (VBVar 1) Closed.top) ty.
Proof.
  set (G := ctx v).
  assert (m : VHasType F U G (VBVar 2) (Closed.motive v))
    by (apply VDF_bvar; unfold G, ctx; vlk).
  assert (f : VHasType F U G (VBVar 1) (premise 3))
    by (apply VDF_bvar; unfold G, ctx; vlk).
  assert (p : VHasType F U G (VBVar 0) prop) by (apply VDF_bvar; unfold G, ctx; vlk).
  pose proof (VHasType_app (ctor_wf _) p) as c.
  assert (a : VHasType F U (premise 3 :: G)
    (VLam Closed.top (VApp (VBVar 1) Closed.top))
    (VForallE Closed.top (VApp (VBVar 4) (VBVar 0)))).
  { refine (VHasType_lam (Closed.top_wf F U _) _).
    apply (supply (v:=v)); unfold G, ctx; try apply VDF_bvar; vlk. }
  assert (b : VHasType F U (Closed.top :: G)
    (VApp (VBVar 2) Closed.top) (VApp (VBVar 3) (VBVar 0))).
  { apply (supply (v:=v)); unfold G, ctx; try apply VDF_bvar; vlk. }
  pose proof (VDF_beta (elim_body v G) m) as e1.
  pose proof (VDF_trans (VDF_appDF e1 f) (VDF_beta a f)) as e2.
  exact (VDF_trans (VDF_appDF e2 c) (VDF_beta b c)).
Qed.

Lemma compare v : vlevel_wf U v -> VEnvWF F ->
  (safe_target U v = false -> selectors F) ->
  VIsDefEq F U (ctx v) (lhs v) result ty.
Proof.
  intros w wf cond. refine (VDF_trans (compute v) _).
  assert (m : VHasType F U (ctx v) (VBVar 2) (Closed.motive v))
    by (apply VDF_bvar; unfold ctx; vlk).
  assert (f : VHasType F U (ctx v) (VBVar 1) (premise 3))
    by (apply VDF_bvar; unfold ctx; vlk).
  assert (p : VHasType F U (ctx v) (VBVar 0) prop)
    by (apply VDF_bvar; unfold ctx; vlk).
  destruct (safe_target U v) eqn:s.
  - unfold safe_target in s. apply Nat.eqb_eq in s.
    pose proof (VHasType_app m (VHasType_app (ctor_wf _) p)) as t.
    exact (VDF_proofIrrel (VDF_defeqDF (@VDF_sortDF F U (ctx v) v VLZero
      w I (strat_rank_zero w s)) t) (VIsDefEq_refl_r (compute v)) (VHasType_app f p)).
  - assert (wg : VCtxWF F U (ctx v)).
    { exact (strat_cons (strat_cons (@strat_cons F U [] _ _ I (motive_wf [] w))
        (premise_wf v [])) (VHasType_sort F U _ VLZero I)). }
    exact (VDF_symm (VDF_appDF f (proj1 (prop_selector_test wf)
      (cond eq_refl) _ _ _ _ wg p (Closed.top_wf F U _)))).
Qed.

Lemma iota v : vlevel_wf U v -> VEnvWF F ->
  (safe_target U v = false -> selectors F) ->
  VIsDefEq F U [] (interpret (images v) (bind v (call U)))
    (interpret (images v) (branch v)) (interpret (images v) (prod v)).
Proof.
  intros w wf cond. pose proof (proj1 (VIsDefEq_levelWF (@elim_wf v w) I)) as scope.
  cbn [bind call interpret]. change (images v HiddenDecl.F) with (elim v).
  rewrite (vinstL_params scope).
  exact (VDF_lamDF (motive_wf [] w) (VDF_lamDF (premise_wf v [])
    (VDF_lamDF (VHasType_sort F U _ VLZero I) (compare w wf cond)))).
Qed.
End Typing.

Lemma signatures E F U v : vlevel_wf U v ->
  venv_add_induct venv_empty (decl U v) = Some E -> realizes E F (images v).
Proof.
  intros w add c ci k. destruct (HiddenGraph.signature_case add k)
    as [[-> ->]|[[-> ->]|[-> ->]]].
  - exact (@elim_wf F U v w).
  - exact (@ctor_wf F 0 []).
  - exact (Closed.top_wf F 0 []).
Qed.

Lemma rules E F U v : vlevel_wf U v ->
  venv_add_induct venv_empty (decl U v) = Some E -> VEnvWF F ->
  (safe_target U v = false -> selectors F) -> realizes_rules E F (images v).
Proof.
  intros w add wf cond. cbn in add. inversion add; subst E. intros df [->|[]].
  exact (iota w wf cond).
Qed.
End Erase.

Theorem interpret_hidden {U v E F} :
  vlevel_wf U v -> venv_add_induct venv_empty (decl U v) = Some E ->
  VEnvWF F -> (safe_target U v = false -> selectors F) ->
  forall W G x y T, VIsDefEq E W G x y T ->
  let tr := interpret (Erase.images v) in
  VIsDefEq F W (map tr G) (tr x) (tr y) (tr T).
Proof.
  intros w add wf cond. exact (@interpret_judgment _ (Erase.closed v) E F wf
    (Erase.signatures F w add) (Erase.rules w add wf cond)).
Qed.

Theorem pure_test {U v E F} :
  vlevel_wf U v -> venv_add_induct venv_empty (decl U v) = Some E ->
  VEnvWF F -> (PureInclusion E F <-> (safe_target U v = false -> selectors F)).
Proof.
  intros w add wf. split.
  - intros sub bad.
    refine (sub 0 [] _ _ _ (Forall_nil _) _ _ _
      (proj2 (prop_selector_test (VEnvDeclsWF_to_VEnvWF (step w add)))
        (unsafe_props w add bad))); cbn; tauto.
  - intros cond W G x y T hg hx hy ht h.
    pose proof (interpret_hidden w add wf cond h) as out.
    cbn zeta in out. rewrite (interpret_ctx_free _ hg), (interpret_free _ hx),
      (interpret_free _ hy), (interpret_free _ ht) in out. exact out.
Qed.

Print Assumptions Erase.closed.
Print Assumptions Erase.ctor_wf.
Print Assumptions Erase.motive_wf.
Print Assumptions Erase.premise_wf.
Print Assumptions Erase.supply.
Print Assumptions Erase.elim_body.
Print Assumptions Erase.elim_wf.
Print Assumptions Erase.compute.
Print Assumptions Erase.compare.
Print Assumptions Erase.iota.
Print Assumptions Erase.signatures.
Print Assumptions Erase.rules.
Print Assumptions interpret_hidden.
Print Assumptions pure_test.
