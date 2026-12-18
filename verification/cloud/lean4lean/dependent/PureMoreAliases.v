(* SPDX-License-Identifier: Apache-2.0
   Alias cycles are harmless for declarative injectivity. This is not a
   termination statement for any evaluator using oriented unfolding.
   Every member of a finite graph has the same polymorphic signature.
   Edge directions, parallel edges and cyclic dependencies are immaterial. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import PullTrace PureMoreTransport PureMoreSchedule
  PureMoreTrace PureMoreGraph.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Equivalence.
Context {E F H : VEnv} {ci : VConstant} {ns : list name}
  {es : list (name * name)}
  (we : VEnvWF E) (wf : VEnvWF F) (wh : VEnvWF H)
  (valid : Endpoints ns es)
  (graph : Adds E F (map (alias_name ci) ns) (map (alias_rule ci) es))
  (star : Adds E H (map (alias_name ci) ns)
    (map (star_rule ci (root es)) (leaves es ns))).

Lemma star_to_graph : IncludedTheory H F.
Proof.
  apply theory_inclusion; [exact wf| |].
  - intros x a h. exact (proj2 (added_constants graph {| vcv_name:=x; vcv_const:=a |})
      (proj1 (added_constants star {| vcv_name:=x; vcv_const:=a |}) h)).
  - intros d h. apply (added_rules star) in h as [edge|old].
    + apply in_map_iff in edge as [x [<- hx]].
      apply filter_In in hx as [has _].
      change (linked F ci x (root es x)). eapply rooted_link; [exact valid| | |exact has].
      * intros y hy. apply VHasType_const0; [exact wf|].
        exact (proj2 (added_constants graph (alias_name ci y))
          (or_introl (in_map (alias_name ci) ns y hy))).
      * intros y z hyz.
        exact (VIsDefEq_extra0 wf (proj2 (added_rules graph (alias_rule ci (y,z)))
          (or_introl (in_map (alias_rule ci) es (y,z) hyz)))).
    + exact (VIsDefEq_extra0 wf (proj2 (added_rules graph d) (or_intror old))).
Qed.

Lemma star_link x : In x ns -> linked H ci x (root es x).
Proof.
  intro hx. destruct (proj1 (centre_or_leaf es ns x) hx) as [center|leaf].
  - apply filter_In in center as [_ same]. unfold is_root in same.
    apply name_eqb_eq in same. rewrite same. apply VHasType_const0; [exact wh|].
    exact (proj2 (added_constants star (alias_name ci x))
      (or_introl (in_map (alias_name ci) ns x hx))).
  - exact (VIsDefEq_extra0 wh (proj2 (added_rules star (star_rule ci (root es) x))
      (or_introl (in_map _ _ _ leaf)))).
Qed.

Lemma graph_to_star : IncludedTheory F H.
Proof.
  apply theory_inclusion; [exact wh| |].
  - intros x a h. exact (proj2 (added_constants star {| vcv_name:=x; vcv_const:=a |})
      (proj1 (added_constants graph {| vcv_name:=x; vcv_const:=a |}) h)).
  - intros d h. apply (added_rules graph) in h as [edge|old].
    + apply in_map_iff in edge as [[x y] [<- hxy]].
      destruct (valid hxy) as [hx hy].
      pose proof (star_link hx) as xroot. rewrite (rooted_edge hxy) in xroot.
      exact (VDF_trans xroot (VDF_symm (star_link hy))).
    + exact (VIsDefEq_extra0 wh (proj2 (added_rules star d) (or_intror old))).
Qed.

Theorem graph_same_theory : SameTheory F H.
Proof. split; [exact graph_to_star|exact star_to_graph]. Qed.
End Equivalence.

Theorem graph_injectivity E F ci ns es :
  VEnvWF E -> DefEqInjectivity E ->
  VConstantWF E ci -> NoDup ns ->
  (forall x, In x ns -> venv_constants E x = None) ->
  Endpoints ns es -> VEnvWF F ->
  Adds E F (map (alias_name ci) ns) (map (alias_rule ci) es) ->
  DefEqInjectivity F.
Proof.
  intros we inj ty unique fresh valid wf graph.
  destruct (schedule_sound (star_schedule we ty unique fresh valid) we inj)
    as (H & wh & stars & added).
  apply (proj2 (same_theory_injectivity wf wh
    (graph_same_theory wf wh valid graph added))).
  exact stars.
Qed.

Definition mutual_aliases ci es := VDMutualDef (map (alias_def ci) es).

Theorem mutual_aliases_step E ci es :
  VEnvWF E -> DefEqInjectivity E -> VConstantWF E ci ->
  NoDup (map fst es) ->
  (forall x, In x (map fst es) -> venv_constants E x = None) ->
  Endpoints (map fst es) es ->
  exists F, VDeclWF E (mutual_aliases ci es) F /\ DefEqInjectivity F.
Proof.
  intros we inj ty unique fresh valid.
  set (ns := map fst es).
  set (ds := map (alias_def ci) es).
  assert (cs : map vdv_const ds = map (alias_name ci) ns).
  { unfold ds, ns. rewrite !map_map. reflexivity. }
  assert (df : map vdef_to_defeq ds = map (alias_rule ci) es).
  { unfold ds. rewrite map_map. reflexivity. }
  assert (all : forall dv, In dv ds -> VConstantWF E (vdv_to_constant dv)).
  { intros dv h. apply in_map_iff in h as [p [<- _]]. exact ty. }
  assert (ok : exists M, venv_add_consts E ds = Some M).
  { unfold venv_add_consts. rewrite cs. apply exists_addConstVals.
    - intros c hc. apply in_map_iff in hc as [x [<- hx]]. exact (fresh x hx).
    - rewrite alias_names. exact unique. }
  destruct ok as [M add].
  pose proof (proj1 (venv_add_consts_wf we all add)) as wm.
  assert (vals : forall dv, In dv ds -> VDefValWF M dv).
  { intros dv h. apply in_map_iff in h as [[x y] [<- edge]].
    unfold venv_add_consts in add. rewrite cs in add.
    exact (VHasType_const0 wm (venv_add_const_vals_constants add
      (in_map (alias_name ci) ns y (proj2 (valid x y edge))))). }
  pose proof (@VDeclWF_mutualDef E M ds all add vals) as step.
  exists (venv_add_defeqs M ds). split; [exact step|].
  apply (graph_injectivity (F:=venv_add_defeqs M ds) we inj ty unique fresh valid
    (proj1 (VDeclWF_wf we step))).
  rewrite <- df. change (Adds E (venv_add_defeqs M ds)
    (map (alias_name ci) ns) (map vdef_to_defeq ds)).
  rewrite <- cs. exact (adds_mutual add).
Qed.

Print Assumptions graph_same_theory.
Print Assumptions graph_injectivity.
Print Assumptions mutual_aliases_step.
