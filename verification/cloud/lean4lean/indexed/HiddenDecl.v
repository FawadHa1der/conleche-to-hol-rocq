(** Declarative counterpart of Singleton.Hidden. The iota rule
    abstracts over a motive, a minor premise and the hidden field.
    Universe zero is generated. A free motive universe is a
    counterfactual proposal, rejected by the admission gate. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax Inductive SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Singleton PureMoreTrace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition prop := VSort VLZero.
Definition B := VConst owner [].
Definition C := VConst maker [].
Definition F := rec_name owner.
Definition bSig := Build_VConstant 0 prop.
Definition cSig := Build_VConstant 0 (VForallE prop B).
Definition bVal := Build_VConstVal bSig owner.
Definition cVal := Build_VConstVal cSig maker.

Definition motive v := VForallE B (VSort v).
Definition fiber i := VApp (VBVar i) (VApp C (VBVar 0)).
Definition minor := VForallE prop (fiber 1).
Definition recTy v := VForallE (motive v) (VForallE minor
  (VForallE B (VApp (VBVar 2) (VBVar 0)))).
Definition recVal U v := Build_VConstVal (Build_VConstant U (recTy v)) F.
Definition bind v t := VLam (motive v) (VLam minor (VLam prop t)).
Definition prod v := VForallE (motive v) (VForallE minor (VForallE prop (fiber 2))).
Definition call U := VApp (VApp (VApp (VConst F (vlevel_params U))
  (VBVar 2)) (VBVar 1)) (VApp C (VBVar 0)).
Definition result := VApp (VBVar 1) (VBVar 0).
Definition branch v := bind v result.
Definition rule U v := Build_VDefEq U (bind v (call U)) (branch v) (prod v).
Definition decl U v := Build_VInductDecl 0 0
  [Build_VInductiveType bVal [cVal]] [recVal U v] [rule U v].
Definition ctx v := [prop;minor;motive v].

Record Base (E : VEnv) : Prop := {
  knowsB : venv_constants E owner = Some bSig;
  knowsC : venv_constants E maker = Some cSig
}.

Section Typing.
Context {E : VEnv} {U : nat} {v : VLevel} (h : Base E) (w : vlevel_wf U v).

Lemma tb G : VHasType E U G B prop.
Proof. exact (@VHasType_const E U G owner bSig [] (knowsB h) (Forall_nil _) eq_refl). Qed.
Lemma tc G : VHasType E U G C (VForallE prop B).
Proof. exact (@VHasType_const E U G maker cSig [] (knowsC h) (Forall_nil _) eq_refl). Qed.
Lemma tm G : VHasType E U G (motive v) (VSort (VLIMax VLZero (VLSucc v))).
Proof. exact (VHasType_forallE (tb G) (VHasType_sort E U _ v w)). Qed.

Lemma tfiber G i : VLookup (prop :: G) i (motive v) ->
  VHasType E U (prop :: G) (fiber i) (VSort v).
Proof.
  intro m. exact (VHasType_app (VDF_bvar m)
    (VHasType_app (tc _) (@VDF_bvar E U _ _ _ (VLookupZero prop G)))).
Qed.

Lemma tminor : VHasType E U [motive v] minor (VSort (VLIMax (VLSucc VLZero) v)).
Proof.
  refine (VHasType_forallE (VHasType_sort E U _ VLZero I) _). apply tfiber. vlk.
Qed.

Lemma trec : VConstantWF E (vcv_const (recVal U v)).
Proof.
  split; [|cbn; repeat split; lia]. eexists.
  refine (VHasType_forallE (tm []) (VHasType_forallE tminor (VHasType_forallE (tb _) _))).
  refine (@VHasType_app E U _ (VBVar 2) (VBVar 0) B (VSort v) _ _);
    apply VDF_bvar; vlk.
Qed.

Lemma tprod : VHasType E U [] (prod v)
  (VSort (VLIMax (VLIMax VLZero (VLSucc v))
    (VLIMax (VLIMax (VLSucc VLZero) v) (VLIMax (VLSucc VLZero) v)))).
Proof.
  refine (VHasType_forallE (tm []) (VHasType_forallE tminor
    (VHasType_forallE (VHasType_sort E U _ VLZero I) _))). apply tfiber. vlk.
Qed.

Lemma tbind t : VHasType E U (ctx v) t (fiber 2) ->
  VHasType E U [] (bind v t) (prod v).
Proof.
  intro ty. exact (VHasType_lam (tm [])
    (VHasType_lam tminor (VHasType_lam (VHasType_sort E U _ VLZero I) ty))).
Qed.

Lemma tcall : venv_constants E F = Some (Build_VConstant U (recTy v)) ->
  VHasType E U (ctx v) (call U) (fiber 2).
Proof.
  intro k.
  pose proof (@VHasType_const E U (ctx v) F (Build_VConstant U (recTy v))
    (vlevel_params U) k (vlevel_params_wf _) (vlevel_params_length _)) as f.
  assert (ok : vlevelWF U (recTy v)) by (cbn; repeat constructor; exact w).
  cbn [vc_type] in f. rewrite (vinstL_params ok) in f.
  assert (m : VHasType E U (ctx v) (VBVar 2) (motive v)) by (apply VDF_bvar; unfold ctx; vlk).
  assert (a : VHasType E U (ctx v) (VBVar 1) (VForallE prop (fiber 3)))
    by (apply VDF_bvar; unfold ctx; vlk).
  exact (VHasType_app (VHasType_app (VHasType_app f m) a)
    (VHasType_app (tc _) (@VDF_bvar E U _ _ _ (VLookupZero prop [minor;motive v])))).
Qed.

Lemma tresult : VHasType E U (ctx v) result (fiber 2).
Proof.
  refine (@VHasType_app E U _ (VBVar 1) (VBVar 0) prop (fiber 3) _ _);
    apply VDF_bvar; unfold ctx; vlk.
Qed.
End Typing.

Theorem declaration_wf U v : vlevel_wf U v -> VInductDeclWF venv_empty (decl U v).
Proof.
  intro w. constructor.
  - intros cv _. reflexivity.
  - cbn. repeat constructor; cbn; intuition discriminate.
  - intros cv [<-|[<-|[]]]; reflexivity.
  - intros cv [<-|[]]. split; [eexists; apply VHasType_sort; exact I|exact I].
  - intros M a cv [<-|[]]. split; [|cbn; tauto].
    pose proof (@venv_add_const_vals_constants venv_empty [bVal] M a bVal
      (or_introl eq_refl)) as k.
    eexists. exact (VHasType_forallE (VHasType_sort M 0 [] VLZero I)
      (@VHasType_const M 0 [prop] owner bSig [] k (Forall_nil _) eq_refl)).
  - intros M N a b cv [<-|[]]. apply trec; [|exact w].
    cbn in a. inversion a; subst M. cbn in b. inversion b; subst N. constructor; reflexivity.
  - intros M N P a b c df [<-|[]].
    assert (h : Base P).
    { cbn in a. inversion a; subst M. cbn in b. inversion b; subst N.
      cbn in c. inversion c; subst P. constructor; reflexivity. }
    pose proof (@venv_add_const_vals_constants N [recVal U v] P c
      (recVal U v) (or_introl eq_refl)) as k.
    split; [exact (tbind h w (tcall h w k))|]. split.
    + exact (tbind h w (@tresult P U v)).
    + cbn; repeat split; lia.
Qed.

Lemma step U v E : vlevel_wf U v -> venv_add_induct venv_empty (decl U v) = Some E ->
  VEnvDeclsWF [VDInduct (decl U v)] E.
Proof.
  intros w add. eapply VEnvDeclsWF_decl;
    [exact (@VDeclWF_induct _ _ _ (declaration_wf w) add)|constructor].
Qed.

Lemma signature U v E : venv_add_induct venv_empty (decl U v) = Some E ->
  Base E /\ venv_constants E F = Some (Build_VConstant U (recTy v)).
Proof. intro add. cbn in add. inversion add; subst E. split; [constructor|]; reflexivity. Qed.

Theorem prop_safe U v E :
  vlevel_wf U v -> vlevel_equiv v VLZero ->
  venv_add_induct venv_empty (decl U v) = Some E -> DefEqInjectivity E.
Proof.
  intros w z add. apply staged_injectivity with (ds:=[VDInduct (decl U v)]).
  eapply staged_proof_step.
  - constructor.
  - exact (@VDeclWF_induct _ _ _ (declaration_wf w) add).
  - reflexivity.
  - intros M N P a b c df [<-|[]].
    assert (h : Base P).
    { cbn in a. inversion a; subst M. cbn in b. inversion b; subst N.
      cbn in c. inversion c; subst P. constructor; reflexivity. }
    eapply VDF_defeqDF; [|exact (tprod h w)].
    apply VDF_sortDF; [cbn; tauto|exact I|]. intro ls. cbn. rewrite z. reflexivity.
Qed.

Print Assumptions tb.
Print Assumptions tc.
Print Assumptions tm.
Print Assumptions tfiber.
Print Assumptions tminor.
Print Assumptions trec.
Print Assumptions tprod.
Print Assumptions tbind.
Print Assumptions tcall.
Print Assumptions tresult.
Print Assumptions declaration_wf.
Print Assumptions step.
Print Assumptions signature.
Print Assumptions prop_safe.
