(* SPDX-License-Identifier: Apache-2.0
   Finite systems of aliases at a shared, possibly polymorphic type.
   An edge x -> y asks for the rule x.{us} = y.{us}. No well-founded
   direction on the edges is assumed. We compress the undirected graph
   to stars, whose centres need only fresh constants. *)
From Stdlib Require Import List Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import PullTrace PureMoreTransport PureMoreSchedule.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition alias_name (ci : VConstant) (x : name) : VConstVal :=
  {| vcv_name:=x; vcv_const:=ci |}.
Definition alias_term (ci : VConstant) (x : name) :=
  VConst x (vlevel_params (vc_uvars ci)).
Definition alias_def (ci : VConstant) (p : name * name) : VDefVal :=
  {| vdv_const:=alias_name ci (fst p); vdv_value:=alias_term ci (snd p) |}.
Definition alias_rule ci p := vdef_to_defeq (alias_def ci p).
Definition linked (F : VEnv) (ci : VConstant) (x y : name) :=
  VIsDefEq F (vc_uvars ci) [] (alias_term ci x) (alias_term ci y) (vc_type ci).

Definition redirect (x y z : name) := if name_eqb z y then x else z.
Fixpoint root (es : list (name * name)) (x : name) : name :=
  match es with
  | [] => x
  | (a,b) :: tail =>
      redirect (root tail a) (root tail b) (root tail x)
  end.

Definition Endpoints (ns : list name) (es : list (name * name)) :=
  forall a b, In (a,b) es -> In a ns /\ In b ns.

Lemma rooted_edge es a b : In (a,b) es -> root es a = root es b.
Proof.
  induction es as [|[x y] rest ih]; intro h; [contradiction|].
  cbn [root]. destruct h as [eq|h].
  - inversion eq; subst. unfold redirect. rewrite name_eqb_refl.
    destruct (name_eqb (root rest a) (root rest b)); reflexivity.
  - rewrite (ih h). reflexivity.
Qed.

Lemma rooted_vertex ns es :
  Endpoints ns es -> forall x, In x ns -> In (root es x) ns.
Proof.
  induction es as [|[a b] rest ih]; intros valid x hx; [exact hx|].
  specialize (ih (fun c d h => valid c d (or_intror h))).
  cbn [root]. unfold redirect at 1.
  destruct (name_eqb (root rest x) (root rest b)).
  - exact (ih a (proj1 (valid a b (or_introl eq_refl)))).
  - exact (ih x hx).
Qed.

Lemma rooted_twice es x : root es (root es x) = root es x.
Proof.
  revert x. induction es as [|[a b] rest ih]; intro x; [reflexivity|].
  cbn [root]. unfold redirect.
  destruct (name_eqb (root rest x) (root rest b)) eqn:h.
  - rewrite ih. destruct (name_eqb (root rest a) (root rest b)); reflexivity.
  - rewrite ih, h. reflexivity.
Qed.

Lemma rooted_link F ci ns es :
  Endpoints ns es ->
  (forall x, In x ns -> linked F ci x x) ->
  (forall x y, In (x,y) es -> linked F ci x y) ->
  forall x, In x ns -> linked F ci x (root es x).
Proof.
  induction es as [|[a b] rest ih]; intros valid self edge x hx; [exact (self x hx)|].
  destruct (valid a b (or_introl eq_refl)) as [ha hb].
  specialize (ih (fun c d h => valid c d (or_intror h)) self
    (fun c d h => edge c d (or_intror h))).
  cbn [root]. unfold redirect at 1.
  destruct (name_eqb (root rest x) (root rest b)) eqn:h; [|exact (ih x hx)].
  apply name_eqb_eq in h. pose proof (ih x hx) as first. rewrite h in first.
  exact (VDF_trans first (VDF_trans (VDF_symm (ih b hb))
    (VDF_trans (VDF_symm (edge a b (or_introl eq_refl))) (ih a ha)))).
Qed.

Definition star_rule ci (f : name -> name) x := alias_rule ci (x,f x).

Lemma star_leaves E ci f ns :
  VEnvWF E -> VConstantWF E ci -> NoDup ns ->
  (forall x, In x ns -> venv_constants E x = None) ->
  (forall x, In x ns -> venv_constants E (f x) = Some ci) ->
  Schedule E (map (alias_name ci) ns) (map (star_rule ci f) ns).
Proof.
  revert E. induction ns as [|x ns ih]; intros E wf ty nd fresh roots; [constructor|].
  inversion nd as [|? ? absent tail]; subst.
  destruct (venv_add_const_eq_none ci (fresh x (or_introl eq_refl))) as [M add].
  pose proof (VHasType_const0 wf (roots x (or_introl eq_refl))) as tx.
  apply (@schedule_delta E M (alias_def ci (x,f x))); [exact tx|exact add|].
  destruct (VDeclWF_wf wf (@VDeclWF_def E M (alias_def ci (x,f x)) tx add))
    as [good ord].
  apply ih; [exact good|exact (VConstantWF_mono ord ty)|exact tail| |].
  - intros y hy. simpl.
    rewrite (venv_add_const_lookup_other (m:=y) add).
    + exact (fresh y (or_intror hy)).
    + intro eq. apply absent. now rewrite <- eq.
  - intros y hy. exact (venv_ord_const ord (roots y (or_intror hy))).
Qed.

Definition is_root es x := name_eqb (root es x) x.
Definition centres es := filter (is_root es).
Definition leaves es := filter (fun x => negb (is_root es x)).

Lemma centre_or_leaf es ns x :
  In x ns <-> In x (centres es ns) \/ In x (leaves es ns).
Proof.
  unfold centres, leaves. rewrite !filter_In. destruct (is_root es x); cbn; intuition.
Qed.

Lemma root_centre es ns x :
  Endpoints ns es -> In x ns -> In (root es x) (centres es ns).
Proof.
  intros valid hx. apply filter_In. split; [exact (rooted_vertex valid hx)|].
  unfold is_root. rewrite rooted_twice. apply name_eqb_refl.
Qed.

Lemma alias_names ci ns :
  map vcv_name (map (alias_name ci) ns) = ns.
Proof. induction ns as [|x xs ih]; [reflexivity|]. simpl. now rewrite ih. Qed.

Theorem star_schedule E ci ns es :
  VEnvWF E -> VConstantWF E ci -> NoDup ns ->
  (forall x, In x ns -> venv_constants E x = None) ->
  Endpoints ns es ->
  Schedule E (map (alias_name ci) ns)
    (map (star_rule ci (root es)) (leaves es ns)).
Proof.
  intros wf ty nd fresh valid.
  assert (good : forall c, In c (map (alias_name ci) (centres es ns)) ->
       VConstantWF E (vcv_const c)).
  { intros c h. apply in_map_iff in h as [x [<- _]]. exact ty. }
  assert (free : forall c, In c (map (alias_name ci) (centres es ns)) ->
       venv_constants E (vcv_name c) = None).
  { intros c h. apply in_map_iff in h as [x [<- hx]].
    apply filter_In in hx. exact (fresh _ (proj1 hx)). }
  assert (unique : NoDup (map vcv_name (map (alias_name ci) (centres es ns)))).
  { rewrite alias_names. apply NoDup_filter. exact nd. }
  destruct (exists_addConstVals free unique) as [M add].
  destruct (venv_add_const_vals_wf wf good add) as [wm ord].
  apply schedule_reorder with
    (cs:=map (alias_name ci) (centres es ns) ++ map (alias_name ci) (leaves es ns))
    (ds:=map (star_rule ci (root es)) (leaves es ns)).
  - intro c. rewrite in_app_iff, !in_map_iff. split.
    + intros [[x [eq hx]]|[x [eq hx]]]; exists x; split; try assumption;
        apply (centre_or_leaf es); auto.
    + intros [x [eq hx]]. apply (centre_or_leaf es) in hx as [hc|hl].
      * left. exists x; auto.
      * right. exists x; auto.
  - intro d. reflexivity.
  - apply (schedule_constants good add). apply star_leaves.
    + exact wm.
    + exact (VConstantWF_mono ord ty).
    + apply NoDup_filter. exact nd.
    + intros x hx. apply filter_In in hx as [mem no].
      rewrite (venv_add_const_vals_lookup_none (m:=x) add).
      * exact (fresh x mem).
      * rewrite alias_names. intro yes. apply filter_In in yes.
        rewrite (proj2 yes) in no. discriminate.
    + intros x hx. apply filter_In in hx as [mem _].
      exact (venv_add_const_vals_constants add
        (in_map (alias_name ci) _ _ (root_centre valid mem))).
Qed.

Print Assumptions rooted_edge.
Print Assumptions rooted_twice.
Print Assumptions rooted_link.
Print Assumptions star_leaves.
Print Assumptions star_schedule.
