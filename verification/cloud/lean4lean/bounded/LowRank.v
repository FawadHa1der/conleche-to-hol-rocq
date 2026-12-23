(** Rank one and the pointed model.  The old pointed codes already
    validate a nontrivial instance of proof irrelevance.  No change
    to the level operation, the code hierarchy or the source rules. *)
From LeanPort Require Import PatternConfluence.
From Joint Require Import SepSound GenericRank.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

(** All inhabited pairs in a thin relation cross.  This formulation
    passes directly through dependent function spaces. *)
Definition Thin (R : Rel) := forall a b c d, R a b -> R c d -> R a d.

Lemma thin_pull R T : Ext R T -> Thin T -> Thin R.
Proof.
  intros X H a b c d ab cd. apply X.
  exact (H a b c d (proj1 (X _ _) ab) (proj1 (X _ _) cd)).
Qed.

Lemma thin_functions R F :
  (forall x, R x x -> Thin (F x)) -> PER R -> Thin (arrows R F).
Proof.
  intros H P f g p q fg pq x y xy.
  exact (H x (per_left P xy) _ _ _ _ (fg x y xy) (pq x y xy)).
Qed.

Section Model.
Variable ls : list nat.

(** Rank-zero codes need not be identical syntax. Their decoded
    relations are full and none has a sort head. *)
Lemma zero_no_sort A R : code ls 0 A R -> forall n, ~ obs ls A n.
Proof.
  intros D n [u [W _]]. inversion D; subst; try lia;
    match goal with H : Wh A _ |- _ => discriminate (wh_unique W H) end.
Qed.

Lemma zero_codes_agree A R B T :
  code ls 0 A R -> code ls 0 B T -> univ ls 0 A B.
Proof.
  intros D C. apply univ_iff. exists full.
  split; [exact (pc_ext D (pc_zero D))|].
  split; [exact (pc_ext C (pc_zero C))|].
  split; [exact I|]. intros n. split; intro h; exfalso.
  - exact (zero_no_sort D h).
  - exact (zero_no_sort C h).
Qed.

Lemma thin_zero : Thin (univ ls 0).
Proof.
  intros a b c d ab cd. exact (zero_codes_agree (el_code ab) (el_code (univ_sym cd))).
Qed.

(** When k is one, the sort case refers to the previous lemma, and
    the product case has a fibre at rank one again. *)
Theorem thin_low k A T : code ls k A T -> k <= 1 -> Thin T.
Proof.
  intro H. induction H as [A u T W X | A u T W X P D |
    A A0 B T W C IH X | A A0 B i j R F T W D ID C IC X P H]; intro low.
  - apply (thin_pull X). intros a b c d _ _. exact I.
  - apply (thin_pull X). replace (vlevel_eval ls u) with 0 by lia. apply thin_zero.
  - apply (thin_pull X). intros a b c d _ _. exact I.
  - apply (thin_pull X). apply thin_functions; [|exact (pc_per D)].
    intros x h. apply (IC x h). lia.
Qed.

Lemma valid_thin G A x y u :
  vlevel_eval ls u <= 1 ->
  Valid ls G A A (VSort u) -> Valid ls G x x A -> Valid ls G y y A ->
  Valid ls G x y A.
Proof.
  intros low T X Y s t E. destruct (X _ _ E) as [L P].
  split; [|exact P].
  pose proof (thin_low (el_code (valid_type T E)) low) as thin.
  exact (thin _ _ _ _ L (proj1 (Y _ _ E))).
Qed.

Theorem valid_selectors G v :
  vlevel_eval ls v <= 1 ->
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
  Build_VDefEq 0 (projection (VLSucc VLZero) 1) (projection (VLSucc VLZero) 0)
    (projection_type (VLSucc VLZero)).
Definition selector_env := venv_add_defeq venv_empty selector_rule.

Lemma selector_rule_wf : VDefEqWF venv_empty selector_rule.
Proof.
  set (v := VLSucc VLZero).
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
  - apply valid_beta; assumption.
  - eapply valid_eta; eassumption.
  - apply valid_irrelevant; assumption.
  - destruct H as [->|[]]. exact (@valid_selectors ls G (VLSucc VLZero) (le_n 1)).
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

Theorem selector_sort_inv {U G u v} :
  VCtxWF selector_env U G ->
  VIsDefEqU selector_env U G (VSort u) (VSort v) ->
  vlevel_equiv u v.
Proof.
  intros HG H ls. destruct (selector_inhabited ls HG) as [s X].
  apply tag_sort_inv. exact (selector_forcing HG H X).
Qed.

Theorem selector_sort_pi {U G u A B} :
  VCtxWF selector_env U G ->
  ~ VIsDefEqU selector_env U G (VSort u) (VForallE A B).
Proof.
  intros HG H. destruct (selector_inhabited [] HG) as [s X].
  exact (tag_no_confusion (selector_forcing HG H X)).
Qed.

Theorem selector_no_sort {U G u} :
  VCtxWF selector_env U G ->
  ~ VHasType selector_env U G (VSort u) (VSort VLZero).
Proof.
  intros HG H. destruct (selector_inhabited [] HG) as [s X].
  pose proof (valid_type (selector_sound (VIsDefEq_strong selector_wf HG H)) X) as D.
  exact (zero_no_sort (el_code D)
    (ex_intro _ u (conj (wh_sort u) eq_refl))).
Qed.

Print Assumptions zero_codes_agree.
Print Assumptions thin_low.
Print Assumptions valid_selectors.
Print Assumptions selector_rule_wf.
Print Assumptions selector_wf.
Print Assumptions selector_sound.
Print Assumptions selector_sort_inv.
Print Assumptions selector_sort_pi.
Print Assumptions selector_no_sort.

(** In fact every type in the selector environment has a unique
    universe, even in a context with arbitrary local assumptions. *)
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

(** The cutoff is exact in this model. Above one, a sort and an atom
    give two distinguishable elements of a single universe. *)
Fixpoint low_numeral n :=
  match n with 0 => VLZero | S k => VLSucc (low_numeral k) end.

Lemma low_numeral_eval ls n : vlevel_eval ls (low_numeral n) = n.
Proof. induction n; cbn; congruence. Qed.

Theorem thin_cutoff ls k :
  (forall A T, code ls k A T -> Thin T) <-> k <= 1.
Proof.
  split; [|intros h A T D; exact (thin_low D h)].
  intros H. destruct k as [|[|n]]; try lia.
  pose proof (@sort_code ls (low_numeral (S n))) as D.
  pose proof (@point_sorts ls (low_numeral (S n)) (low_numeral (S n)) eq_refl) as C.
  pose proof (@sort_univ ls (low_numeral n) (low_numeral n) eq_refl) as B.
  rewrite low_numeral_eval in D, C, B.
  specialize (H _ _ D _ _ _ _ B C). apply univ_iff in H.
  destruct H as [R [_ [_ [_ T]]]].
  destruct (proj1 (T n) (ex_intro _ _ (conj (wh_sort _) (low_numeral_eval ls n)))) as [u [W _]].
  assert (F : Wh (point (VSort (low_numeral (S n)))) (HAtom (low_numeral (S n))))
    by (unfold point; eauto using Wh).
  discriminate (wh_unique W F).
Qed.
Print Assumptions selector_rank.
Print Assumptions thin_cutoff.
