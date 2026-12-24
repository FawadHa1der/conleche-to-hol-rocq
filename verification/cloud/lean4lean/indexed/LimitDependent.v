(** The dependent recursor over the two selector indices.
    Each iota rule compares its result with a branch in its
    own fibre. No conversion between the two indices is needed. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import GenericRank PureMoreTrace
  LimitDecl LimitHistory LimitTelescope.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Record Base D : Prop := {
  knowsB : venv_constants D nameB = Some (vcv_const bVal);
  knowsL : venv_constants D nameL = Some (vcv_const lVal);
  knowsR : venv_constants D nameR = Some (vcv_const rVal)
}.

Section Typing.
Context {D:VEnv} {v:VLevel} (h:Base D) (w:vlevel_wf 1 v).

Lemma tt_index G : VHasType D 1 G (T a) (VSort (height a)).
Proof. exact (@selector_type D 1 G a (Nat.lt_0_succ 0)). Qed.

Lemma tp G : VHasType D 1 G (P a) (T a).
Proof.
  refine (VHasType_lam (VHasType_sort D 1 G a (Nat.lt_0_succ 0))
    (VHasType_lam (@VDF_bvar D 1 _ _ _ (VLookupZero (VSort a) G))
      (VHasType_lam (@VDF_bvar D 1 _ _ _
        (VLookupSucc (VBVar 0) (VLookupZero (VSort a) G))) _))).
  apply VDF_bvar. vlk.
Qed.

Lemma tq G : VHasType D 1 G (Q a) (T a).
Proof.
  refine (VHasType_lam (VHasType_sort D 1 G a (Nat.lt_0_succ 0))
    (VHasType_lam (@VDF_bvar D 1 _ _ _ (VLookupZero (VSort a) G))
      (VHasType_lam (@VDF_bvar D 1 _ _ _
        (VLookupSucc (VBVar 0) (VLookupZero (VSort a) G))) _))).
  apply VDF_bvar. vlk.
Qed.

Lemma tb G : VHasType D 1 G (B a) (bTy a).
Proof. exact (@family_type D (knowsB h) 1 a (Nat.lt_0_succ 0) G). Qed.
Lemma tl G : VHasType D 1 G (L a) (lTy a).
Proof.
  exact (@VHasType_const D 1 G nameL _ [a] (knowsL h)
    (Forall_cons a (Nat.lt_0_succ 0) (Forall_nil _)) eq_refl).
Qed.
Lemma tr G : VHasType D 1 G (R a) (rTy a).
Proof.
  exact (@VHasType_const D 1 G nameR _ [a] (knowsR h)
    (Forall_cons a (Nat.lt_0_succ 0) (Forall_nil _)) eq_refl).
Qed.

Lemma tdom G : VHasType D 1 (T a::G) (VApp (B a) (VBVar 0)) (VSort VLZero).
Proof. exact (VHasType_app (tb _) (@VDF_bvar D 1 _ _ _ (VLookupZero (T a) G))). Qed.

Lemma tm : VHasType D 1 [] (motive v)
  (VSort (VLIMax (height a) (VLIMax VLZero (VLSucc v)))).
Proof.
  exact (VHasType_forallE (tt_index [])
    (VHasType_forallE (tdom []) (VHasType_sort D 1 _ v w))).
Qed.

Lemma tleft : VHasType D 1 [motive v] atL (VSort v).
Proof.
  exact (VHasType_app (VHasType_app
    (@VDF_bvar D 1 _ _ _ (VLookupZero (motive v) [])) (tp _)) (tl _)).
Qed.

Lemma tright : VHasType D 1 [atL;motive v] atR (VSort v).
Proof.
  exact (VHasType_app (VHasType_app
    (@VDF_bvar D 1 _ _ _ (VLookupSucc atL (VLookupZero (motive v) []))) (tq _)) (tr _)).
Qed.

Lemma recursor_wf : VConstantWF D (vcv_const (recVal v)).
Proof.
  split; [|cbn; repeat split; lia]. eexists.
  refine (VHasType_forallE tm (VHasType_forallE tleft (VHasType_forallE tright
    (VHasType_forallE (tt_index _) (VHasType_forallE (tdom _) _))))).
  set (G := dom :: T a :: ctx v).
  assert (m : VHasType D 1 G (VBVar 4) (motive v)) by (apply VDF_bvar; unfold G,ctx; vlk).
  assert (i : VHasType D 1 G (VBVar 1) (T a)) by (apply VDF_bvar; unfold G; vlk).
  exact (VHasType_app (VHasType_app m i)
    (@VDF_bvar D 1 _ _ _ (VLookupZero dom (T a :: ctx v)))).
Qed.

Lemma tbind x A : VHasType D 1 (ctx v) x A ->
  VHasType D 1 [] (bind v x) (prod v A).
Proof.
  intro hx. exact (VHasType_lam tm (VHasType_lam tleft (VHasType_lam tright hx))).
Qed.

Lemma tfirst : VHasType D 1 (ctx v) (VBVar 1) (fibre 2 (P a) (L a)).
Proof. apply VDF_bvar; unfold ctx; vlk. Qed.
Lemma tsecond : VHasType D 1 (ctx v) (VBVar 0) (fibre 2 (Q a) (R a)).
Proof. apply VDF_bvar; unfold ctx; vlk. Qed.

Lemma partial : venv_constants D nameF = Some (vcv_const (recVal v)) ->
  VHasType D 1 (ctx v) applied (over (fibre 4 (VBVar 1) (VBVar 0))).
Proof.
  intro k.
  pose proof (@VHasType_const D 1 (ctx v) nameF _ [a] k
    (vlevel_params_wf 1) eq_refl) as f.
  assert (ok : vlevelWF 1 (recTy v)) by (cbn; repeat constructor; exact w).
  change (VHasType D 1 (ctx v) (F a) (vinstL (vlevel_params 1) (recTy v))) in f.
  rewrite (vinstL_params ok) in f.
  assert (m : VHasType D 1 (ctx v) (VBVar 2) (motive v))
    by (apply VDF_bvar; unfold ctx; vlk).
  exact (VHasType_app (VHasType_app (VHasType_app f m) tfirst) tsecond).
Qed.

Lemma rules_wf : venv_constants D nameF = Some (vcv_const (recVal v)) ->
  forall df, In df (vid_iotas (decl v)) -> VDefEqWF D df.
Proof.
  intros k df [<-|[<-|[]]].
  - split; [exact (tbind (VHasType_app (VHasType_app (partial k) (tp _)) (tl _)))|].
    split; [exact (tbind tfirst)|cbn; repeat split; lia].
  - split; [exact (tbind (VHasType_app (VHasType_app (partial k) (tq _)) (tr _)))|].
    split; [exact (tbind tsecond)|cbn; repeat split; lia].
Qed.
End Typing.

Theorem declaration_wf {v} : vlevel_wf 1 v -> VInductDeclWF venv_empty (decl v).
Proof.
  intro w. constructor.
  - intros cv _. reflexivity.
  - exact (vid_wf_nodup LimitHistory.declaration_wf).
  - exact (vid_wf_uvars LimitHistory.declaration_wf).
  - exact (vid_wf_types LimitHistory.declaration_wf).
  - exact (vid_wf_ctors LimitHistory.declaration_wf).
  - intros M N x y cv [<-|[]]. apply recursor_wf; [|exact w].
    cbn in x. inversion x; subst M. cbn in y. inversion y; subst N. constructor; reflexivity.
  - intros M N D x y z. apply rules_wf; [|exact w|].
    + cbn in x. inversion x; subst M. cbn in y. inversion y; subst N.
      cbn in z. inversion z; subst D. constructor; reflexivity.
    + exact (@venv_add_const_vals_constants N [recVal v] D z (recVal v) (or_introl eq_refl)).
Qed.

Theorem history {v} : vlevel_wf 1 v -> VEnvDeclsWF [VDInduct (decl v)] (env v).
Proof.
  intro w. eapply VEnvDeclsWF_decl;
    [exact (@VDeclWF_induct _ _ _ (declaration_wf w) (added v))|constructor].
Qed.


(** At a proposition-valued motive each closed computation already
    follows from proof irrelevance at the end of the signature stage. *)
Theorem prop_safe {v} : vlevel_wf 1 v -> vlevel_equiv v VLZero ->
  DefEqInjectivity (env v).
Proof.
  intros w zero. apply staged_injectivity with (ds:=[VDInduct (decl v)]).
  eapply staged_proof_step.
  - constructor.
  - exact (@VDeclWF_induct _ _ _ (declaration_wf w) (added v)).
  - reflexivity.
  - intros M N D x y z df hd.
    assert (h : Base D).
    { cbn in x. inversion x; subst M. cbn in y. inversion y; subst N.
      cbn in z. inversion z; subst D. constructor; reflexivity. }
    assert (good : forall A, VHasType D 1 (ctx v) A (VSort v) ->
      VHasType D 1 [] (prod v A) (VSort VLZero)).
    { intros A ty. eapply VDF_defeqDF; [|exact (VHasType_forallE (tm h w)
        (VHasType_forallE (tleft h) (VHasType_forallE (tright h) ty)))].
      apply VDF_sortDF; [cbn; repeat split; try exact w; lia|exact I|].
      intro ls. cbn [vlevel_eval]. rewrite zero. reflexivity. }
    assert (m : VHasType D 1 (ctx v) (VBVar 2) (motive v))
      by (apply VDF_bvar; unfold ctx; vlk).
    destruct hd as [<-|[<-|[]]].
    + exact (good _ (VHasType_app (VHasType_app m (tp _)) (tl h _))).
    + exact (good _ (VHasType_app (VHasType_app m (tq _)) (tr h _))).
Qed.

Theorem small_injective : DefEqInjectivity (env VLZero).
Proof. exact (@prop_safe VLZero I (vlevel_equiv_refl _)). Qed.

Print Assumptions tt_index.
Print Assumptions tp.
Print Assumptions tq.
Print Assumptions tb.
Print Assumptions tl.
Print Assumptions tr.
Print Assumptions tdom.
Print Assumptions tm.
Print Assumptions tleft.
Print Assumptions tright.
Print Assumptions recursor_wf.
Print Assumptions tbind.
Print Assumptions tfirst.
Print Assumptions tsecond.
Print Assumptions partial.
Print Assumptions rules_wf.
Print Assumptions declaration_wf.
Print Assumptions history.
Print Assumptions prop_safe.
Print Assumptions small_injective.
