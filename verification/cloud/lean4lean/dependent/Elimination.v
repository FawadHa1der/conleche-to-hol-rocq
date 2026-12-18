(** A genuinely dependent elimination rule for a two-constructor
    proposition. Exactly which universe expressions can its motive
    inhabit without destroying injectivity? *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import ProofBranches PureMoreTrace PureMoreTransport
  StrengthClosed StratChain StratClosed.
Import ListNotations Branches.
Set Implicit Arguments.
Unset Strict Implicit.

Module Elim.
Definition motive v := VForallE B (VSort v).
Definition atL := VApp (VBVar 0) L.
Definition atR := VApp (VBVar 1) R.
Definition bind v t := VLam (motive v) (VLam atL (VLam atR t)).
Definition prod v t := VForallE (motive v) (VForallE atL (VForallE atR t)).
Definition family i x := VApp (VBVar i) x.
Definition recTy v := prod v (VForallE B (family 3 (VBVar 0))).
Definition recVal U v := Build_VConstVal (Build_VConstant U (recTy v)) nameF.
Definition call U x :=
  VApp (VApp (VApp (VApp (VConst nameF (vlevel_params U))
    (VBVar 2)) (VBVar 1)) (VBVar 0)) x.
Definition rule U v x i := Build_VDefEq U (bind v (call U x))
  (bind v (VBVar i)) (prod v (family 2 x)).
Definition decl U v := Build_VInductDecl 0 0
  [Build_VInductiveType bVal [lVal; rVal]] [recVal U v] [rule U v L 1;rule U v R 0].
Definition ctx v := [atR;atL;motive v].

Record Base E : Prop := {
  knowsB : venv_constants E nameB = Some bSig;
  knowsL : venv_constants E nameL = Some cSig;
  knowsR : venv_constants E nameR = Some cSig
}.

Section Types.
Context {E : VEnv} {U : nat} {v : VLevel} (h : Base E) (wv : vlevel_wf U v).

Lemma tb G : VHasType E U G B (VSort VLZero).
Proof. exact (@VHasType_const E U G nameB bSig [] (knowsB h) (Forall_nil _) eq_refl). Qed.
Lemma tl G : VHasType E U G L B.
Proof. exact (@VHasType_const E U G nameL cSig [] (knowsL h) (Forall_nil _) eq_refl). Qed.
Lemma tr G : VHasType E U G R B.
Proof. exact (@VHasType_const E U G nameR cSig [] (knowsR h) (Forall_nil _) eq_refl). Qed.
Lemma tm G : VHasType E U G (motive v) (VSort (VLIMax VLZero (VLSucc v))).
Proof. exact (VHasType_forallE (tb G) (VHasType_sort E U _ v wv)). Qed.
Lemma tleft : VHasType E U [motive v] atL (VSort v).
Proof. exact (VHasType_app (@VHasType_bvar E U _ _ _ (VLookupZero (motive v) [])) (tl _)). Qed.
Lemma tright : VHasType E U [atL;motive v] atR (VSort v).
Proof.
  refine (@VHasType_app E U _ (VBVar 1) R B (VSort v) _ (tr _)).
  apply VDF_bvar; vlk.
Qed.
Lemma tfamily G i x :
  VLookup G i (motive v) -> VHasType E U G x B ->
  VHasType E U G (family i x) (VSort v).
Proof. intros lookup tx. exact (VHasType_app (VDF_bvar lookup) tx). Qed.

Lemma product_typed t :
  VHasType E U (ctx v) t (VSort v) ->
  VHasType E U [] (prod v t)
    (VSort (VLIMax (VLIMax VLZero (VLSucc v)) (VLIMax v (VLIMax v v)))).
Proof.
  intro a. exact (VHasType_forallE (tm [])
    (VHasType_forallE tleft (VHasType_forallE tright a))).
Qed.

Lemma recursor_typed : VConstantWF E (vcv_const (recVal U v)).
Proof.
  split; [|cbn; repeat split; lia].
  eexists. refine (VHasType_forallE (tm [])
    (VHasType_forallE tleft (VHasType_forallE tright
     (VHasType_forallE (tb _) _)))).
  apply tfamily; [vlk|apply VDF_bvar; vlk].
Qed.

Lemma bind_typed t T : VHasType E U (ctx v) t T -> VHasType E U [] (bind v t) (prod v T).
Proof. intro y. exact (VHasType_lam (tm []) (VHasType_lam tleft (VHasType_lam tright y))). Qed.

Lemma fst_typed : VHasType E U (ctx v) (VBVar 1) (family 2 L).
Proof. apply VDF_bvar; unfold ctx; vlk. Qed.
Lemma snd_typed : VHasType E U (ctx v) (VBVar 0) (family 2 R).
Proof. apply VDF_bvar; unfold ctx; vlk. Qed.

Lemma partial (wf : VEnvWF E)
    (known : venv_constants E nameF = Some (Build_VConstant U (recTy v))) :
  VHasType E U (ctx v)
    (VApp (VApp (VApp (VConst nameF (vlevel_params U)) (VBVar 2)) (VBVar 1)) (VBVar 0))
    (VForallE B (family 3 (VBVar 0))).
Proof.
  pose proof (VHasType_weak0 (ctx v) (VEnvWF_closed wf) (VHasType_const0 wf known)) as f.
  assert (p : VHasType E U (ctx v) (VBVar 2) (motive v)) by (apply VDF_bvar; unfold ctx; vlk).
  exact (VHasType_app (VHasType_app (VHasType_app f p) fst_typed) snd_typed).
Qed.
End Types.

Definition constant U v := Build_VConstant U (recTy v).

Lemma make_rules E U v :
  vlevel_wf U v -> Base E -> VEnvWF E ->
  venv_constants E nameF = Some (constant U v) ->
  forall df, In df (vid_iotas (decl U v)) -> VDefEqWF E df.
Proof.
  intros wv h wf known df [<-|[<-|[]]].
  - split.
    + exact (bind_typed h wv (VHasType_app (partial wf known) (tl h _))).
    + split; [exact (bind_typed h wv (@fst_typed E U v))|cbn; repeat split; lia].
  - split.
    + exact (bind_typed h wv (VHasType_app (partial wf known) (tr h _))).
    + split; [exact (bind_typed h wv (@snd_typed E U v))|cbn; repeat split; lia].
Qed.

Lemma constructors M N U v :
  venv_add_const_vals venv_empty (ind_type_consts (decl U v)) = Some M ->
  venv_add_const_vals M (ind_ctor_consts (decl U v)) = Some N ->
  Base N /\ VEnvWF N.
Proof.
  intros a b. split.
  - cbn in a. inversion a; subst M. cbn in b. inversion b; subst N. constructor; reflexivity.
  - pose proof (proj1 (venv_add_const_vals_wf VEnvWF_empty
      (vid_wf_types bad_wf) a)) as w.
    exact (proj1 (venv_add_const_vals_wf w (vid_wf_ctors bad_wf a) b)).
Qed.

Theorem declaration_wf U v : vlevel_wf U v -> VInductDeclWF venv_empty (decl U v).
Proof.
  intro wv. constructor.
  - intros cv _. reflexivity.
  - exact (vid_wf_nodup bad_wf).
  - exact (vid_wf_uvars bad_wf).
  - exact (vid_wf_types bad_wf).
  - exact (vid_wf_ctors bad_wf).
  - intros M N a b cv [<-|[]].
    exact (recursor_typed (proj1 (constructors a b)) wv).
  - intros M N P a b c.
    destruct (constructors a b) as [h wf].
    pose proof (@venv_add_const_vals_wf N [recVal U v] P wf
      ltac:(intros cv [<-|[]]; exact (recursor_typed h wv)) c) as h'.
    apply make_rules; [exact wv| |exact (proj1 h')|].
    + constructor; apply (venv_ord_const (proj2 h'));
        [exact (knowsB h)|exact (knowsL h)|exact (knowsR h)].
    + exact (@venv_add_const_vals_constants N [recVal U v] P c
        (recVal U v) (or_introl eq_refl)).
Qed.

Lemma step U v E :
  vlevel_wf U v -> venv_add_induct venv_empty (decl U v) = Some E ->
  VEnvDeclsWF [VDInduct (decl U v)] E.
Proof.
  intros wv add. eapply VEnvDeclsWF_decl;
    [exact (@VDeclWF_induct _ _ _ (declaration_wf wv) add)|constructor].
Qed.

Lemma signature U v E :
  venv_add_induct venv_empty (decl U v) = Some E ->
  Base E /\ venv_constants E nameF = Some (constant U v).
Proof.
  intro add. cbn in add. inversion add; subst E. split; [constructor|]; reflexivity.
Qed.

(** In a context P : B → Sort v, l : P L, r : P R, both branches
    are convertible, at the very first fibre P L. *)
Theorem branches U v E :
  vlevel_wf U v -> venv_add_induct venv_empty (decl U v) = Some E ->
  VIsDefEq E U (ctx v) (VBVar 1) (VBVar 0) (family 2 L).
Proof.
  intros wv add.
  pose proof (VEnvDeclsWF_to_VEnvWF (step wv add)) as wf.
  pose proof (VEnvWF_closed wf) as cl.
  destruct (signature add) as [h known].
  pose proof (VIsDefEq_extra0 wf
    (@addInduct_iotas _ _ _ (rule U v L 1) add (or_introl eq_refl))) as left.
  pose proof (VIsDefEq_extra0 wf
    (@addInduct_iotas _ _ _ (rule U v R 0) add (or_intror (or_introl eq_refl)))) as right.
  assert (lr : VIsDefEq E U (ctx v) L R B).
  { exact (VDF_proofIrrel (tb h _) (tl h _) (tr h _)). }
  pose proof (partial wf known) as rec.
  assert (eq : VIsDefEq E U (ctx v) (call U L) (call U R) (family 2 L)).
  { exact (VDF_appDF rec lr). }
  assert (l : VIsDefEq E U (ctx v) (call U L) (VBVar 1) (family 2 L)).
  { pose proof (VIsDefEq_refl_l eq) as lt.
    pose proof (@fst_typed E U v) as lx.
    pose proof (VHasType_lam (tright h) lt) as a.
    pose proof (VHasType_lam (tright h) lx) as b.
    exact (apply_at_fresh cl
      (apply_at_fresh cl (apply_at_fresh cl left (VHasType_lam (tleft h) a)
        (VHasType_lam (tleft h) b)) a b) lt lx). }
  assert (r : VIsDefEq E U (ctx v) (call U R) (VBVar 0) (family 2 R)).
  { pose proof (VHasType_app rec (tr h _)) as rt.
    pose proof (@snd_typed E U v) as rx.
    pose proof (VHasType_lam (tright h) rt) as a.
    pose proof (VHasType_lam (tright h) rx) as b.
    exact (apply_at_fresh cl
      (apply_at_fresh cl (apply_at_fresh cl right (VHasType_lam (tleft h) a)
        (VHasType_lam (tleft h) b)) a b) rt rx). }
  assert (pred : VHasType E U (ctx v) (VBVar 2) (motive v)) by (apply VDF_bvar; unfold ctx; vlk).
  exact (VDF_trans (VDF_symm l) (VDF_trans eq (VDF_defeqDF (VDF_appDF pred (VDF_symm lr)) r))).
Qed.

(** In the zero universe, exactly the same rules are redundant. *)
Theorem prop_safe U v E :
  vlevel_wf U v -> vlevel_equiv v VLZero ->
  venv_add_induct venv_empty (decl U v) = Some E -> DefEqInjectivity E.
Proof.
  intros wv zero add. apply staged_injectivity with (ds:=[VDInduct (decl U v)]).
  eapply staged_proof_step.
  - constructor.
  - exact (@VDeclWF_induct _ _ _ (declaration_wf wv) add).
  - reflexivity.
  - intros M N P a b c df hd.
    assert (h : Base P).
    { cbn in a. inversion a; subst M. cbn in b. inversion b; subst N.
      cbn in c. inversion c; subst P. constructor; reflexivity. }
    assert (good : forall x, VHasType P U (ctx v) x B ->
      VHasType P U [] (prod v (family 2 x)) (VSort VLZero)).
    { intros x hx.
      assert (lk : VLookup (ctx v) 2 (motive v)) by (unfold ctx; vlk).
      pose proof (product_typed h wv (tfamily lk hx)) as pt.
      eapply VDF_defeqDF; [|exact pt].
      apply VDF_sortDF; [cbn; tauto|exact I|].
      intro ls. cbn. rewrite zero. reflexivity. }
    destruct hd as [<-|[<-|[]]]; [exact (good L (tl h _))|exact (good R (tr h _))].
Qed.

Print Assumptions recursor_typed.
Print Assumptions declaration_wf.
Print Assumptions branches.
Print Assumptions step.
Print Assumptions prop_safe.
End Elim.
