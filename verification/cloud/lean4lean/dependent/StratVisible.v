(** A constant can be erased with a finite table of level instances.
    The table positions read by the context and the endpoints matter.
    Any positions used only by a derivation may subsequently be dropped. *)
From Stdlib Require Export List Arith.PeanoNat Lia.
From LeanPort Require Export Syntax SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition visible c G x y :=
  ctx_c_levels c G ++ expr_c_levels c x ++ expr_c_levels c y.

Lemma visible_spec c G x y :
  incl (ctx_c_levels c G) (visible c G x y) /\
  incl (expr_c_levels c x) (visible c G x y) /\
  incl (expr_c_levels c y) (visible c G x y).
Proof.
  unfold visible. repeat split.
  - apply incl_appl, incl_refl.
  - apply incl_appr, incl_appl, incl_refl.
  - apply incl_appr, incl_appr, incl_refl.
Qed.

Lemma visible_sub {ci U V W} :
  ac_verts_valid ci U W -> incl V W -> ac_verts_valid ci U V.
Proof.
  unfold ac_verts_valid. rewrite !Forall_forall.
  exact (fun ok sub x h => ok x (sub x h)).
Qed.

Lemma visible_app {ci U V W} :
  ac_verts_valid ci U V -> ac_verts_valid ci U W -> ac_verts_valid ci U (V ++ W).
Proof. unfold ac_verts_valid. apply (fun a b => proj2 (Forall_app _ _ _) (conj a b)). Qed.

Lemma visible_valid {E F c ci U G x y} :
  VEnvWF E -> VConstantWF E ci -> venv_add_const E c ci = Some F ->
  VCtxWF F U G -> VExprWF F U G x -> VExprWF F U G y ->
  ac_verts_valid ci U (visible c G x y).
Proof.
  intros wf ct add wg [A tx] [B ty].
  destruct (@ac_forward_ctx_exists E c ci F wf ct add U G wg) as [g [vg [ig _]]].
  pose proof (visible_sub (ac_verts_valid_endpoints vg) ig) as cg.
  destruct (@ac_forward_exists E c ci F wf ct add U G _ _ _ tx) as [e [ve [ix _]]].
  destruct (@ac_forward_exists E c ci F wf ct add U G _ _ _ ty) as [d [vd [iy _]]].
  exact (visible_app cg (visible_app
    (visible_sub (visible_app (ac_verts_valid_endpoints ve) cg) ix)
    (visible_sub (visible_app (ac_verts_valid_endpoints vd) cg) iy))).
Qed.

Lemma edge_coverage {L V} : incl (edge_endpoints L) V ->
  forall a b, In (a,b) L -> In a V /\ In b V.
Proof.
  intros sub a b h. destruct (edge_endpoints_in h) as [ha hb].
  exact (conj (sub _ ha) (sub _ hb)).
Qed.

Lemma erase_same c f g d x :
  (forall ls, In ls (expr_c_levels c x) -> f ls = g ls) ->
  erase_c c f d x = erase_c c g d x.
Proof.
  revert d. induction x as [| |m ls| | |]; intros d same; cbn in *; try reflexivity.
  - destruct (name_eqb m c); [rewrite (same ls (or_introl eq_refl))|]; reflexivity.
  - f_equal; [apply IHx1|apply IHx2]; intros v h; apply same, in_or_app; auto.
  - f_equal; [apply IHx1|apply IHx2]; intros v h; apply same, in_or_app; auto.
  - f_equal; [apply IHx1|apply IHx2]; intros v h; apply same, in_or_app; auto.
Qed.

Lemma erase_ctx_same c f g G :
  (forall ls, In ls (ctx_c_levels c G) -> f ls = g ls) ->
  erase_c_ctx c f G = erase_c_ctx c g G.
Proof.
  unfold ctx_c_levels. induction G as [|A G ih]; cbn; intro same; [reflexivity|].
  f_equal; [apply erase_same|apply ih]; intros v h; apply same, in_or_app; auto.
Qed.

Lemma erase_closed c f d x m :
  vclosedN d x ->
  (forall ls, In ls (expr_c_levels c x) -> f ls < m) ->
  vclosedN (d+m) (erase_c c f d x).
Proof.
  revert d. induction x as [| |p ls| | |]; intros d cl bound; cbn in *.
  - lia.
  - exact I.
  - destruct (name_eqb p c); [cbn; pose proof (bound ls (or_introl eq_refl)); lia|exact I].
  - destruct cl. split; [apply IHx1|apply IHx2]; auto;
      intros v h; apply bound, in_or_app; auto.
  - destruct cl. split; [apply IHx1|apply (IHx2 (S d))]; auto;
      intros v h; apply bound, in_or_app; auto.
  - destruct cl. split; [apply IHx1|apply (IHx2 (S d))]; auto;
      intros v h; apply bound, in_or_app; auto.
Qed.

Lemma erase_ctx_closed c f G D :
  VCtxClosed G -> VCtxClosed D ->
  (forall ls, In ls (ctx_c_levels c G) -> f ls < length D) ->
  VCtxClosed (erase_c_ctx c f G ++ D).
Proof.
  unfold ctx_c_levels. induction G as [|A G ih]; cbn; intros cl cd bound; [exact cd|].
  destruct cl as [cg ca]. split.
  - apply ih; auto. intros v h; apply bound, in_or_app; auto.
  - rewrite length_app, erase_c_ctx_length. apply erase_closed; auto.
    intros v h; apply bound, in_or_app; auto.
Qed.

Lemma oldest_lift G D :
  VCtxClosed G -> VCtxLiftN (length D) (length G) G (G ++ D).
Proof.
  induction G as [|A G ih]; intros cl; cbn.
  - replace (VCtxLiftN (length D) 0 [] D) with (VCtxLiftN (length D) 0 [] (D++[]))
      by now rewrite app_nil_r. constructor. reflexivity.
  - destruct cl as [cg ca]. pose proof (VCtxLiftN_succ A (ih cg)) as w.
    now rewrite (@vclosedN_vliftN_eq _ _ _ ca) in w.
Qed.

Print Assumptions visible_valid.
Print Assumptions erase_same.
Print Assumptions erase_ctx_closed.
Print Assumptions oldest_lift.
