(** Soundness of the rank-two model for open strong typing derivations.
    Env, Valid and the structural lemmas follow SepSound. The extra
    lambda premise and the masked beta observations are handled here
    using the relation on the domain and transport along the fibre. *)
From LeanPort Require Import PatternConfluence.
From Joint Require Import GenericRank.
From Joint Require Export TwoProduct.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Semantics.
Variable ls : list nat.

Fixpoint Env (G : list VExpr) (s t : VSubst) : Prop :=
  match G with
  | [] => True
  | A :: G' =>
    let a := vsubst_tail s in
    let b := vsubst_tail t in
    Env G' a b /\
    (exists i, univ ls i (vsubst a A) (vsubst b A)) /\
    El ls (vsubst a A) (s 0) (t 0)
  end.

Definition Valid G e f A := forall s t, Env G s t ->
  El ls (vsubst s A) (vsubst s e) (vsubst t f) /\
  exists i, univ ls i (vsubst s A) (vsubst t A).

Lemma env_cons G s t A x y i : Env G s t ->
  univ ls i (vsubst s A) (vsubst t A) ->
  El ls (vsubst s A) x y ->
  Env (A :: G) (vsubst_cons s x) (vsubst_cons t y).
Proof. intros E D T. split; [exact E|]. split; [exists i; exact D|exact T]. Qed.

Lemma env_sym G s t : Env G s t -> Env G t s.
Proof.
  revert s t. induction G as [|A G IH]; intros s t; [exact (fun x => x)|].
  intros [E [[i D] T]]. split; [exact (IH _ _ E)|].
  split; [exists i; exact (univ_sym D)|].
  apply (el_eq D). eapply per_sym; [exact (el_per D)|exact T].
Qed.

Lemma env_left G s t : Env G s t -> Env G s s.
Proof.
  revert s t. induction G as [|A G IH]; intros s t; [exact (fun x => x)|].
  intros [E [[i D] T]]. split; [exact (IH _ _ E)|].
  split; [exists i; exact (univ_left D)|exact (per_left (el_per D) T)].
Qed.

Lemma env_right G s t : Env G s t -> Env G t t.
Proof. intros E; exact (env_left (env_sym E)). Qed.

Lemma env_lookup G i A : VLookup G i A -> Valid G (VBVar i) (VBVar i) A.
Proof.
  intros H. induction H; intros s t [E [D T]]; rewrite !vlift_vsubst.
  - split; assumption.
  - exact (IHVLookup _ _ E).
Qed.

Lemma valid_sym G e f A : Valid G e f A -> Valid G f e A.
Proof.
  intros H s t E. destruct (H _ _ (env_sym E)) as [T [i D]].
  split; [|exists i; apply univ_sym; exact D].
  apply (el_eq D). eapply per_sym; [exact (el_per D)|exact T].
Qed.

Lemma valid_trans G e f g A : Valid G e f A -> Valid G f g A -> Valid G e g A.
Proof.
  intros H K s t E. destruct (K _ _ E) as [T [i D]].
  split; [|exists i; exact D].
  eapply per_trans; [exact (el_per D)|exact (proj1 (H _ _ (env_left E)))|exact T].
Qed.

Lemma valid_type G A B u s t : Valid G A B (VSort u) -> Env G s t ->
  univ ls (vlevel_eval ls u) (vsubst s A) (vsubst t B).
Proof. intros H E. apply el_sort. exact (proj1 (H _ _ E)). Qed.

Lemma valid_left G A B u s t : Valid G A B (VSort u) -> Env G s t ->
  univ ls (vlevel_eval ls u) (vsubst s A) (vsubst t A).
Proof.
  intros H E.
  exact (univ_trans (valid_type H E) (univ_sym (valid_type H (env_right E)))).
Qed.

Lemma valid_conv G e f A B u :
  Valid G A B (VSort u) -> Valid G e f A -> Valid G e f B.
Proof.
  intros D H s t E.
  pose proof (valid_type D (env_left E)) as X.
  split.
  - apply (el_eq X). exact (proj1 (H _ _ E)).
  - exists (vlevel_eval ls u). exact (univ_trans (univ_sym X) (valid_type D E)).
Qed.

Lemma valid_fib G A B C u i s t : Env G s t ->
  univ ls i (vsubst s A) (vsubst t A) ->
  Valid (A :: G) B C (VSort u) ->
  Fib ls (vsubst s A) (vsubst (vsubst_lift s) B)
    (vsubst (vsubst_lift t) C) (vlevel_eval ls u).
Proof.
  intros E D H x y X. rewrite !vinst_vlift_cons.
  exact (valid_type H (env_cons E D X)).
Qed.

Lemma valid_pi G A B C D u v :
  Valid G A C (VSort u) -> Valid (A :: G) B D (VSort v) ->
  Valid G (VForallE A B) (VForallE C D) (VSort (VLIMax u v)).
Proof.
  intros H K s t E. split.
  - apply el_sort. exact (univ_pi (valid_type H E) (valid_fib E (valid_left H E) K)).
  - exists (S (vlevel_eval ls (VLIMax u v))). apply sort_univ; reflexivity.
Qed.

Lemma one_imax i j : vlevel_imax_nat i j = 1 -> i <= 1 /\ j = 1.
Proof. destruct j; cbn [vlevel_imax_nat]; lia. Qed.

(** Moving the left argument to its masked representative preserves
    the decoded fibre. This also handles the case where the right
    lambda carries a converted domain annotation. *)
Lemma mask_fibre i j A C B x y :
  univ ls i A C -> Fib ls A B B j -> El ls A x y ->
  Ext (El ls (vinst0 B (mask i A x))) (El ls (vinst0 B x)).
Proof.
  intros D F X. exact (el_eq (F _ _ (el_mask_l D (per_left (el_per D) X)))).
Qed.

Lemma valid_lam G A C B e f u v :
  Valid G A C (VSort u) -> Valid (A :: G) B B (VSort v) ->
  Valid (A :: G) e f B ->
  Valid G (VLam A e) (VLam C f) (VForallE A B).
Proof.
  intros H K L s t E.
  pose proof (valid_left H E) as D.
  pose proof (valid_type H E) as AC.
  pose proof (valid_fib E D K) as F.
  pose proof (fib_left D F) as FF.
  pose proof (pc_shape (el_code AC)) as SA.
  pose proof (pc_shape (el_code (univ_sym AC))) as SC.
  split; [|eexists; exact (univ_pi D F)].
  apply (el_pi_in (univ_left D) FF).
  - intro rank. destruct (one_imax rank) as [small one].
    pose proof (el_point AC) as p.
    pose proof (F _ _ p) as fp. rewrite one in fp.
    rewrite !vinst_vlift_cons in fp.
    destruct (proj1 (el_one fp _ _) (proj1 (L _ _ (env_cons E D p)))) as [le lf].
    split; cbn [vsubst].
    + eapply low_lam; [exact SA|exact small|]. now rewrite vinst_vlift_cons.
    + eapply low_lam; [exact SC|exact small|]. now rewrite vinst_vlift_cons.
  - intros x y X. cbn [vsubst].
    eapply per_wh; [exact (el_per (F _ _ X))|
      apply same_sym; apply (same_beta SA)|apply same_sym; apply (same_beta SC)|].
    apply (mask_fibre AC FF X).
    rewrite !vinst_vlift_cons. exact (proj1 (L _ _ (env_cons E D (el_mask AC X)))).
Qed.

Lemma valid_app G A B f g a b u v :
  Valid G A A (VSort u) -> Valid (A :: G) B B (VSort v) ->
  Valid G f g (VForallE A B) -> Valid G a b A ->
  Valid G (vinst0 B a) (vinst0 B b) (VSort v) ->
  Valid G (VApp f a) (VApp g b) (vinst0 B a).
Proof.
  intros H K L N M s t E.
  pose proof (valid_type H E) as D.
  pose proof (valid_fib E D K) as F.
  split; [|eexists; exact (valid_left M E)].
  pose proof (proj1 (L _ _ E)) as R.
  pose proof (el_pi_out (univ_left D) (fib_left D F) R) as Q.
  rewrite vsubst_vinst.
  exact (Q _ _ (proj1 (N _ _ E))).
Qed.

(** Only the left side contracts in the model. The syntactic
    right side still uses the original argument, which is related
    to the masked one at the annotated domain. *)
Lemma valid_beta G A B e x u v :
  Valid G A A (VSort u) -> Valid (A :: G) B B (VSort v) ->
  Valid (A :: G) e e B -> Valid G x x A ->
  Valid G (vinst0 B x) (vinst0 B x) (VSort v) ->
  Valid G (VApp (VLam A e) x) (vinst0 e x) (vinst0 B x).
Proof.
  intros H K L N M s t E.
  pose proof (valid_type H E) as D.
  pose proof (valid_fib E D K) as F.
  pose proof (proj1 (N _ _ E)) as X.
  split; [|eexists; exact (valid_type M E)].
  rewrite !vsubst_vinst.
  eapply per_wh; [exact (el_per (F _ _ X))|
    apply same_sym; apply (same_beta (pc_shape (el_code D)))|apply same_refl|].
  apply (mask_fibre D (fib_left D F) X).
  rewrite !vinst_vlift_cons. exact (proj1 (L _ _ (env_cons E D (el_mask_l D X)))).
Qed.

Lemma eta_inst e x :
  vinst0 (VApp (vlift e) (VBVar 0)) x = VApp e x.
Proof.
  unfold vinst0. cbn [vinst]. unfold vlift. rewrite vinst_vliftN_one.
  f_equal. change (vliftN 0 0 x = x). apply vliftN_zero.
Qed.

Lemma valid_eta G A B e u v :
  Valid G A A (VSort u) -> Valid (A :: G) B B (VSort v) ->
  Valid G e e (VForallE A B) ->
  Valid G (VLam A (VApp (vlift e) (VBVar 0))) e (VForallE A B).
Proof.
  intros H K L s t E.
  pose proof (valid_type H E) as D.
  pose proof (valid_fib E D K) as F.
  pose proof (fib_left D F) as FF.
  pose proof (pc_shape (el_code D)) as SA.
  destruct (L _ _ E) as [R Y]. split; [|exact Y].
  pose proof (el_pi_out (univ_left D) FF R) as Q.
  cbn [vsubst]. rewrite vlift_vsubst_lift.
  apply (el_pi_in (univ_left D) FF).
  - intro rank. destruct (one_imax rank) as [small one].
    pose proof (univ_pi D F) as pi. rewrite rank in pi.
    pose proof (el_point D) as p.
    pose proof (F _ _ p) as fp. rewrite one in fp.
    split.
    + eapply low_lam; [exact SA|exact small|]. rewrite eta_inst.
      exact (proj1 (proj1 (el_one fp _ _) (Q _ _ p))).
    + exact (proj2 (proj1 (el_one pi _ _) R)).
  - intros x y X.
    eapply per_wh; [exact (el_per (F _ _ X))|
      apply same_sym; apply (same_beta SA)|apply same_refl|].
    rewrite eta_inst. apply (mask_fibre D FF X). exact (Q _ _ (el_mask_l D X)).
Qed.

Lemma valid_irrelevant G p e f :
  Valid G p p (VSort VLZero) -> Valid G e f p.
Proof.
  intros D s t E. pose proof (valid_type D E) as X.
  split; [apply (el_zero X); exact I|exists 0; exact X].
Qed.

Lemma valid_sort G l l' : vlevel_equiv l l' ->
  Valid G (VSort l) (VSort l') (VSort (VLSucc l)).
Proof.
  intros H s t E. split.
  - apply el_sort. apply sort_univ; apply H.
  - exists (S (vlevel_eval ls (VLSucc l))). apply sort_univ; reflexivity.
Qed.

End Semantics.

Section Model.
Variable ls : list nat.

Lemma valid_thin G A x y u :
  vlevel_eval ls u <= 2 ->
  Valid ls G A A (VSort u) -> Valid ls G x x A -> Valid ls G y y A ->
  Valid ls G x y A.
Proof.
  intros low T X Y s t E. destruct (X _ _ E) as [L P].
  split; [|exact P].
  pose proof (thin_low (el_code (valid_type T E)) low) as thin.
  exact (thin _ _ _ _ L (proj1 (Y _ _ E))).
Qed.

Theorem valid_selectors G v :
  vlevel_eval ls v <= 2 ->
  Valid ls G (projection v 1) (projection v 0) (projection_type v).
Proof.
  intro low.
  pose proof (@valid_sort ls G v v (vlevel_equiv_refl _)) as U.
  pose proof (@env_lookup ls _ _ _ (VLookupZero (VSort v) G)) as X.
  pose proof (@env_lookup ls _ _ _
    (VLookupSucc (VBVar 0) (VLookupZero (VSort v) G))) as X'.
  pose proof (@env_lookup ls _ _ _
    (VLookupSucc (VBVar 1) (VLookupSucc (VBVar 0) (VLookupZero (VSort v) G)))) as X''.
  pose proof (@env_lookup ls _ _ _
    (VLookupSucc (VBVar 1) (VLookupZero (VBVar 0) (VSort v :: G)))) as x.
  pose proof (@env_lookup ls _ _ _
    (VLookupZero (VBVar 1) (VBVar 0 :: VSort v :: G))) as y.
  exact (valid_lam U (valid_pi X (valid_pi X' X''))
    (valid_lam X (valid_pi X' X'') (valid_lam X' X'' (valid_thin low X'' x y)))).
Qed.
End Model.

Definition selector_rule : VDefEq :=
  Build_VDefEq 0 (projection (VLSucc (VLSucc VLZero)) 1) (projection (VLSucc (VLSucc VLZero)) 0)
    (projection_type (VLSucc (VLSucc VLZero))).
Definition selector_env := venv_add_defeq venv_empty selector_rule.

Lemma selector_rule_wf : VDefEqWF venv_empty selector_rule.
Proof.
  set (v := VLSucc (VLSucc VLZero)).
  pose proof (VHasType_sort venv_empty 0 [] v I) as ty.
  pose proof (@VHasType_bvar venv_empty 0 [VSort v] 0 _ (VLookupZero (VSort v) [])) as a.
  pose proof (@VHasType_bvar venv_empty 0 [VBVar 0; VSort v] 1 _
    (VLookupSucc (VBVar 0) (VLookupZero (VSort v) []))) as b.
  pose proof (@VHasType_bvar venv_empty 0 (generic_context v) 1 _
    (VLookupSucc (VBVar 1) (VLookupZero (VBVar 0) [VSort v]))) as x.
  pose proof (@VHasType_bvar venv_empty 0 (generic_context v) 0 _
    (VLookupZero (VBVar 1) [VBVar 0; VSort v])) as y.
  split; [exact (VHasType_lam ty (VHasType_lam a (VHasType_lam b x)))|].
  split; [exact (VHasType_lam ty (VHasType_lam a (VHasType_lam b y)))|].
  cbn. repeat split; lia.
Qed.

Lemma selector_wf : VEnvWF selector_env.
Proof. exact (VEnvWF_add_defeq VEnvWF_empty selector_rule_wf). Qed.

Section Selector.
Variable ls : list nat.

(** As in SepSound, with the unique additional equation now valid. *)
Theorem selector_sound U G e f A :
  VIsDefEqStrong selector_env U G e f A -> Valid ls G e f A.
Proof.
  intros H. induction H.
  - eapply env_lookup; eassumption.
  - apply valid_sym; assumption.
  - eapply valid_trans; eassumption.
  - apply valid_sort; assumption.
  - discriminate.
  - eapply valid_app; eassumption.
  - eapply valid_lam; eassumption.
  - eapply valid_pi; eassumption.
  - eapply valid_conv; eassumption.
  - eapply valid_beta; eassumption.
  - eapply valid_eta; eassumption.
  - apply valid_irrelevant; assumption.
  - destruct H as [->|[]]. exact (@valid_selectors ls G (VLSucc (VLSucc VLZero)) (le_n 2)).
Qed.

Lemma selector_inhabited U G :
  VCtxWF selector_env U G -> exists s, Env ls G s s.
Proof.
  induction G as [|A G IH]; intros HG.
  - exists vsubst_id; exact I.
  - destruct HG as [HG [u H]]. destruct (IH HG) as [s E].
    pose proof (valid_type (selector_sound (VIsDefEq_strong selector_wf HG H)) E) as D.
    exists (vsubst_cons s (point (vsubst s A))).
    exact (env_cons E D (el_point D)).
Qed.

Lemma selector_sort_el U G l A b :
  VHasTypeStrong selector_env U G (VSort l) A b ->
  forall s, Env ls G s s ->
  exists k, Ext (El ls (vsubst s A)) (univ ls k).
Proof.
  intros H. remember (VSort l) as e eqn:E in H.
  induction H; try discriminate; intros s X.
  - exists (vlevel_eval ls (VLSucc l')). apply el_sort.
  - eapply IHVHasTypeStrong; eauto.
  - destruct (IHVHasTypeStrong3 E s X) as [k T].
    pose proof (valid_type (selector_sound H0) X) as Y.
    exists k. exact (ext_trans (ext_sym (el_eq Y)) T).
Qed.

Theorem selector_forcing U G l e :
  VCtxWF selector_env U G ->
  VIsDefEqU selector_env U G (VSort l) e ->
  forall s, Env ls G s s -> tag ls (VSort l) (vsubst s e).
Proof.
  intros HG [A H] s X.
  pose proof (VIsDefEq_strong selector_wf HG H) as T.
  destruct (selector_sort_el (proj1 (VIsDefEqStrong_hasType' T)) X) as [k D].
  pose proof (proj1 (D _ _) (proj1 (selector_sound T X))) as K.
  apply univ_iff in K. destruct K as [R [_ [_ [_ W]]]]. exact W.
Qed.
End Selector.

(** Although tags ignore rank zero, either strictly positive side
    suffices to force equality. *)
Lemma tag_sort_inv ls u v : tag ls (VSort u) (VSort v) ->
  vlevel_eval ls u = vlevel_eval ls v.
Proof.
  intro h.
  assert (one : forall a b, tag ls (VSort a) (VSort b) -> 0 < vlevel_eval ls a ->
    vlevel_eval ls b = vlevel_eval ls a).
  { intros a b eq pos.
    destruct (proj1 (eq _) (conj pos (ex_intro _ _ (conj (wh_sort ls a) eq_refl))))
      as [_ [c [w e]]]. inversion w; subst. exact e. }
  destruct (Nat.eq_dec (vlevel_eval ls u) 0), (Nat.eq_dec (vlevel_eval ls v) 0).
  - congruence.
  - apply (one v u (tag_sym h)). lia.
  - symmetry. apply (one u v h). lia.
  - symmetry. apply (one u v h). lia.
Qed.

Theorem selector_sort_inv {U G u v} :
  VCtxWF selector_env U G ->
  VIsDefEqU selector_env U G (VSort u) (VSort v) ->
  vlevel_equiv u v.
Proof.
  intros HG H ls. destruct (selector_inhabited ls HG) as [s X].
  apply tag_sort_inv. exact (selector_forcing HG H X).
Qed.

Theorem selector_sort_pi {U G u A B ls} :
  VCtxWF selector_env U G -> 0 < vlevel_eval ls u ->
  ~ VIsDefEqU selector_env U G (VSort u) (VForallE A B).
Proof.
  intros HG pos H. destruct (selector_inhabited ls HG) as [s X].
  eapply tag_no_confusion; [exact pos|exact (selector_forcing HG H X)].
Qed.

Theorem selector_no_sort {U G u} :
  VCtxWF selector_env U G ->
  ~ VHasType selector_env U G (VSort u) (VSort VLZero).
Proof.
  intros HG H. destruct (selector_inhabited [] HG) as [s X].
  pose proof (valid_type (selector_sound (VIsDefEq_strong selector_wf HG H)) X) as D.
  pose proof (shape_unique (pc_shape (el_code D)) (shape_sort [] u)) as bad. discriminate.
Qed.

Theorem selector_rank {U G A u v} :
  VCtxWF selector_env U G ->
  VHasType selector_env U G A (VSort u) ->
  VHasType selector_env U G A (VSort v) -> vlevel_equiv u v.
Proof.
  intros HG H K ls. destruct (selector_inhabited ls HG) as [s X].
  pose proof (valid_type (selector_sound (VIsDefEq_strong selector_wf HG H)) X) as D.
  pose proof (valid_type (selector_sound (VIsDefEq_strong selector_wf HG K)) X) as C.
  exact (proj1 (pc_unique (el_code D) (el_code C))).
Qed.

Print Assumptions env_cons.
Print Assumptions env_sym.
Print Assumptions env_left.
Print Assumptions env_right.
Print Assumptions env_lookup.
Print Assumptions valid_sym.
Print Assumptions valid_trans.
Print Assumptions valid_type.
Print Assumptions valid_left.
Print Assumptions valid_conv.
Print Assumptions valid_fib.
Print Assumptions valid_pi.
Print Assumptions one_imax.
Print Assumptions mask_fibre.
Print Assumptions valid_lam.
Print Assumptions valid_app.
Print Assumptions valid_beta.
Print Assumptions eta_inst.
Print Assumptions valid_eta.
Print Assumptions valid_irrelevant.
Print Assumptions valid_sort.
Print Assumptions valid_thin.
Print Assumptions valid_selectors.
Print Assumptions selector_rule_wf.
Print Assumptions selector_wf.
Print Assumptions selector_sound.
Print Assumptions selector_inhabited.
Print Assumptions selector_sort_el.
Print Assumptions selector_forcing.
Print Assumptions tag_sort_inv.
Print Assumptions selector_sort_inv.
Print Assumptions selector_sort_pi.
Print Assumptions selector_no_sort.
Print Assumptions selector_rank.
