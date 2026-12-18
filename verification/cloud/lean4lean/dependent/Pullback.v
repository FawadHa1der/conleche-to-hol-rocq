(** A common simulation interface for declaration extensions. Only the
    images of constants may change. They may become variables in a new
    suffix of the context, so the translation remembers the binder depth.

    The source and target are environments from the pinned Rocq port.
    All translations are chosen per derivation, in particular *after*
    the finite set of universe instances is known. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From LeanPort Require Import Syntax Universes SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory InjectivityPreservation.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Record ConstantMap (f : nat -> VExpr -> VExpr) : Prop := {
  cm_bvar : forall d i, f d (VBVar i) = VBVar i;
  cm_sort : forall d u, f d (VSort u) = VSort u;
  cm_app  : forall d a b, f d (VApp a b) = VApp (f d a) (f d b);
  cm_lam  : forall d a b, f d (VLam a b) = VLam (f d a) (f (S d) b);
  cm_pi   : forall d a b, f d (VForallE a b) = VForallE (f d a) (f (S d) b);
  cm_lift : forall d n k e, k <= d ->
    vliftN n k (f d e) = f (n + d) (vliftN n k e);
  cm_inst : forall d k e a,
    vinst (f (S (k + d)) e) (f d a) k = f (k + d) (vinst e a k)
}.

Fixpoint cm_ctx (f : nat -> VExpr -> VExpr) (G : list VExpr) : list VExpr :=
  match G with
  | [] => []
  | T :: H => f (length H) T :: cm_ctx f H
  end.

Definition Pull (E F : VEnv) : Prop :=
  forall U G x y T, VCtxWF E U G -> VIsDefEq E U G x y T ->
    exists f K, ConstantMap f /\ VCtxWF F U (cm_ctx f G ++ K) /\
      VIsDefEq F U (cm_ctx f G ++ K)
        (f (length G) x) (f (length G) y) (f (length G) T).

Lemma cm_ctx_length f G : length (cm_ctx f G) = length G.
Proof. induction G; cbn; auto. Qed.

Lemma cm_ctx_id G : cm_ctx (fun _ e => e) G = G.
Proof. induction G; cbn; congruence. Qed.

Lemma cm_ctx_map f G : cm_ctx (fun _ => f) G = map f G.
Proof. induction G; cbn; congruence. Qed.

Lemma cm_compose f g m :
  ConstantMap f -> ConstantMap g ->
  ConstantMap (fun d e => g (d + m) (f d e)).
Proof.
  intros cf cg. constructor; intros.
  - rewrite (cm_bvar cf), (cm_bvar cg). reflexivity.
  - rewrite (cm_sort cf), (cm_sort cg). reflexivity.
  - rewrite (cm_app cf), (cm_app cg). reflexivity.
  - rewrite (cm_lam cf), (cm_lam cg). reflexivity.
  - rewrite (cm_pi cf), (cm_pi cg). reflexivity.
  - rewrite (cm_lift cg) by lia. rewrite (cm_lift cf) by lia.
    now rewrite Nat.add_assoc.
  - change (vinst (g (S (k + d + m)) (f (S (k + d)) e)) (g (d + m) (f d a)) k =
      g (k + d + m) (f (k + d) (vinst e a k))).
    rewrite <- !Nat.add_assoc. rewrite (cm_inst cg), (cm_inst cf).
    reflexivity.
Qed.

Lemma cm_context_compose f g G K :
  cm_ctx g (cm_ctx f G ++ K) =
  cm_ctx (fun d e => g (d + length K) (f d e)) G ++ cm_ctx g K.
Proof.
  induction G as [|T H ih]; [reflexivity|].
  cbn. now rewrite length_app, cm_ctx_length, ih.
Qed.

Theorem pull_id E : Pull E E.
Proof.
  intros U G x y T wg h. exists (fun _ e => e), [].
  rewrite cm_ctx_id, app_nil_r. split; [constructor; reflexivity|auto].
Qed.

Theorem pull_compose E F D : Pull E F -> Pull F D -> Pull E D.
Proof.
  intros p q U G x y T wg h.
  destruct (p _ _ _ _ _ wg h) as [f [K [cf [wk hk]]]].
  destruct (q _ _ _ _ _ wk hk) as [g [L [cg [wl hl]]]].
  exists (fun d e => g (d + length K) (f d e)), (cm_ctx g K ++ L).
  split; [exact (cm_compose (length K) cf cg)|].
  rewrite cm_context_compose, <- app_assoc in hl, wl.
  rewrite length_app, cm_ctx_length in hl. auto.
Qed.

(** No matching of an argument against the type of a product, or
    strengthening, is used in any of these three simulation lemmas. *)
Theorem pull_definition E dv F :
  VEnvWF E -> VDefValWF E dv ->
  venv_add_const E (vdv_name dv) (vdv_to_constant dv) = Some F ->
  Pull (venv_add_defeq F (vdef_to_defeq dv)) E.
Proof.
  intros wf typed add U G x y T wg h.
  exists (fun _ => vunfold_const (vdv_name dv) (vdv_value dv)), [].
  rewrite cm_ctx_map, app_nil_r. split.
  - pose proof (@ad_rhs_closed E dv wf typed) as closed.
    constructor; intros; try reflexivity.
    + apply vunfold_const_vliftN. exact closed.
    + apply vunfold_const_vinst. exact closed.
  - split.
    + exact (ad_forward_ctx wf typed add wg).
    + exact (ad_forward wf typed add h).
Qed.

Theorem pull_quotient E F :
  VEnvWF E -> VQuotReady E -> venv_add_quot E = Some F -> Pull F E.
Proof.
  intros wf ready add U G x y T wg h.
  exists (fun _ => vquot_id_tr), [].
  rewrite cm_ctx_map, app_nil_r. split.
  - constructor; intros; try reflexivity.
    + apply vquot_id_tr_vliftN.
    + apply vquot_id_tr_vinst.
  - split.
    + exact (vquot_id_tr_ctx_wf wf ready add wg).
    + exact (vquot_id_tr_forward wf ready add h).
Qed.

Lemma cm_ctx_erase c idx G : cm_ctx (erase_c c idx) G = erase_c_ctx c idx G.
Proof. induction G; cbn; congruence. Qed.

Theorem pull_constant E c ci F :
  VEnvWF E -> VConstantWF E ci -> venv_add_const E c ci = Some F -> Pull F E.
Proof.
  intros wf typed add U G x y T wg h.
  destruct (@ac_forward_ctx_exists E c ci F wf typed add U G wg)
    as [a [va [_ g_ok]]].
  destruct (@ac_forward_exists E c ci F wf typed add U G x y T h)
    as [b [vb [_ [_ [_ d_ok]]]]].
  pose proof (ac_edges_valid_app va vb) as vedges.
  pose proof (ac_verts_valid_endpoints vedges) as vverts.
  set (edges := a ++ b) in *.
  set (verts := edge_endpoints edges) in *.
  exists (erase_c c (ac_idx edges verts)), (ac_cbot ci verts).
  rewrite cm_ctx_erase. split.
  - constructor; intros; try reflexivity.
    + now apply erase_c_vliftN.
    + apply erase_c_vinst.
  - split.
    + exact (g_ok edges verts (incl_appl _ (incl_refl _)) vedges vverts
                  (@edge_endpoints_in edges)).
    + exact (d_ok edges verts (incl_appr _ (incl_refl _)) vedges vverts
                  (@edge_endpoints_in edges)).
Qed.

Theorem pull_pure E : VEnvPureWF E -> Pull E venv_empty.
Proof.
  intro h. induction h.
  - apply pull_id.
  - exact (pull_compose (@pull_constant _ _ _ _ (VEnvPureWF_wf h) H H0) IHh).
  - exact (pull_compose (@pull_definition _ _ _ (VEnvPureWF_wf h) H H0) IHh).
Qed.

Print Assumptions pull_compose.
Print Assumptions pull_definition.
Print Assumptions pull_quotient.
Print Assumptions pull_constant.
Print Assumptions pull_pure.
