(** The actual dependent rule, including the explicit index and C P,
    is well typed at every well-scoped motive universe. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import IndexedDecl.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition ctx w v := [prop; minor w; motive v].
Record Base (E:VEnv) (w:bool) : Prop := {
  knowsB : venv_constants E nameB = Some bSig;
  knowsC : venv_constants E nameC = Some (cSig w)
}.

Lemma index_eq E U G w x : VHasType E U G x prop ->
  VIsDefEq E U G (index w x) x prop.
Proof.
  intro h. destruct w; [|exact h].
  pose proof (VDF_beta (@VDF_bvar E U _ _ _ (VLookupZero prop G)) h) as beta.
  cbn in beta. now rewrite vliftN_zero in beta.
Qed.

Section Types.
Context {E : VEnv} {w : bool} {U : nat} {v : VLevel}
  (h : Base E w) (wv : vlevel_wf U v).

Lemma tb G : VHasType E U G B (VForallE prop prop).
Proof. exact (@VHasType_const E U G nameB bSig [] (knowsB h) (Forall_nil _) eq_refl). Qed.
Lemma tc G x : VHasType E U G x prop ->
  VHasType E U G (VApp C x) (VApp B (index w x)).
Proof.
  intro p. pose proof (VHasType_app
    (@VHasType_const E U G nameC (cSig w) [] (knowsC h) (Forall_nil _) eq_refl) p) as a.
  destruct w; cbn in a; now rewrite vliftN_zero in a.
Qed.

Lemma tm G : VHasType E U G (motive v)
  (VSort (VLIMax (VLSucc VLZero) (VLIMax VLZero (VLSucc v)))).
Proof.
  exact (VHasType_forallE (VHasType_sort E U G VLZero I)
    (VHasType_forallE (VHasType_app (tb _) (@VDF_bvar E U _ _ _ (VLookupZero prop G)))
      (VHasType_sort E U _ v wv))).
Qed.

Lemma tminor : VHasType E U [motive v] (minor w) (VSort (VLIMax (VLSucc VLZero) v)).
Proof.
  pose proof (@VDF_bvar E U _ _ _ (VLookupZero prop [motive v])) as p.
  assert (m : VHasType E U [prop;motive v] (VBVar 1) (motive v)) by (apply VDF_bvar; vlk).
  refine (VHasType_forallE (VHasType_sort E U _ VLZero I) _).
  pose proof (tc p) as c. pose proof (VIsDefEq_refl_l (index_eq w p)) as q.
  destruct w; exact (VHasType_app (VHasType_app m q) c).
Qed.

Lemma trec : VConstantWF E (fSig w U v).
Proof.
  split; [|destruct w; cbn; repeat split; lia]. eexists.
  pose proof (@VDF_bvar E U _ _ _ (VLookupZero prop [minor w;motive v])) as p.
  refine (VHasType_forallE (tm []) (VHasType_forallE tminor
    (VHasType_forallE (VHasType_sort E U _ VLZero I)
      (VHasType_forallE (VHasType_app (tb _) p) _)))).
  set (D := VApp B (VBVar 0) :: ctx w v).
  assert (m : VHasType E U D (VBVar 3) (motive v)) by
    (apply VDF_bvar; unfold D,ctx; vlk).
  exact (VHasType_app (VHasType_app m
    (@VDF_bvar E U D _ _ (VLookupSucc _ (VLookupZero prop [minor w;motive v]))))
    (@VDF_bvar E U D _ _ (VLookupZero _ _))).
Qed.

Lemma bind_typed e T : VHasType E U (ctx w v) e T ->
  VHasType E U [] (bind w v e) (prod w v T).
Proof.
  intro ty. exact (VHasType_lam (tm []) (VHasType_lam tminor
    (VHasType_lam (VHasType_sort E U _ VLZero I) ty))).
Qed.

Lemma f_typed G : venv_constants E nameF = Some (fSig w U v) ->
  VHasType E U G (VConst nameF (vlevel_params U)) (recTy w v).
Proof.
  intro k. pose proof (@VHasType_const E U G nameF (fSig w U v)
    (vlevel_params U) k (vlevel_params_wf _) (vlevel_params_length _)) as f.
  assert (ok : vlevelWF U (recTy w v)) by (destruct w; cbn; repeat constructor; exact wv).
  cbn [vc_type fSig] in f. now rewrite (vinstL_params ok) in f.
Qed.

Lemma applied : venv_constants E nameF = Some (fSig w U v) ->
  VHasType E U (ctx w v) (VApp (VApp (VConst nameF (vlevel_params U))
    (VBVar 2)) (VBVar 1))
    (VForallE prop (VForallE (VApp B (VBVar 0)) (fibre 4 (VBVar 1) (VBVar 0)))).
Proof.
  intro k.
  assert (m : VHasType E U (ctx w v) (VBVar 2) (motive v)) by (apply VDF_bvar; unfold ctx; vlk).
  assert (a : VHasType E U (ctx w v) (VBVar 1) (VForallE prop (result w 3)))
    by (destruct w; apply VDF_bvar; unfold ctx; vlk).
  pose proof (f_typed (ctx w v) k) as f.
  destruct w; exact (VHasType_app (VHasType_app f m) a).
Qed.

Lemma tcall : venv_constants E nameF = Some (fSig w U v) ->
  VHasType E U (ctx w v) (call w U) (result w 2).
Proof.
  intro k. pose proof (@VDF_bvar E U _ _ _ (VLookupZero prop [minor w;motive v])) as p.
  pose proof (VIsDefEq_refl_l (index_eq w p)) as q.
  pose proof (applied k) as f. pose proof (tc p) as c.
  destruct w; exact (VHasType_app (VHasType_app f q) c).
Qed.

Lemma tbranch : VHasType E U (ctx w v) branch (result w 2).
Proof.
  clear h.
  assert (f : VHasType E U (ctx w v) (VBVar 1) (VForallE prop (result w 3)))
    by (destruct w; apply VDF_bvar; unfold ctx; vlk).
  destruct w; exact (VHasType_app f (@VDF_bvar E U _ _ _ (VLookupZero prop _))).
Qed.
End Types.

Theorem declaration_wf w U v :
  vlevel_wf U v -> VInductDeclWF venv_empty (decl w U v).
Proof.
  intro wv. constructor.
  - intros cv _. reflexivity.
  - cbn. repeat constructor; cbn; intuition discriminate.
  - intros cv [<-|[<-|[]]]; reflexivity.
  - intros cv [<-|[]]. split; [|cbn;tauto]. eexists.
    exact (VHasType_forallE (VHasType_sort venv_empty 0 [] VLZero I)
      (VHasType_sort venv_empty 0 _ VLZero I)).
  - intros M a cv [<-|[]]. split; [|destruct w; cbn;repeat split;lia].
    assert (k : venv_constants M nameB = Some bSig) by (cbn in a; inversion a; reflexivity).
    eexists. exact (VHasType_forallE (VHasType_sort M 0 [] VLZero I)
      (VHasType_app (@VHasType_const M 0 [prop] nameB bSig [] k (Forall_nil _) eq_refl)
        (VIsDefEq_refl_l (index_eq w (@VDF_bvar M 0 _ _ _ (VLookupZero prop [])))))).
  - intros M N a b cv [<-|[]]. apply trec; [|exact wv].
    cbn in a. inversion a; subst M. cbn in b. inversion b; subst N. constructor; reflexivity.
  - intros M N P a b c df [<-|[]].
    assert (h : Base P w /\ venv_constants P nameF = Some (fSig w U v)).
    { cbn in a. inversion a; subst M. cbn in b. inversion b; subst N.
      cbn in c. inversion c; subst P. split; [constructor|]; reflexivity. }
    destruct h as [h k].
    split; [exact (bind_typed h wv (tcall h wv k))|]. split.
    + exact (bind_typed h wv (@tbranch P w U v)).
    + destruct w; cbn; repeat split; lia.
Qed.

Theorem history w U v E :
  vlevel_wf U v -> venv_add_induct venv_empty (decl w U v) = Some E ->
  VEnvDeclsWF [VDInduct (decl w U v)] E.
Proof.
  intros wv add. eapply VEnvDeclsWF_decl;
    [exact (@VDeclWF_induct _ _ _ (declaration_wf w wv) add)|constructor].
Qed.

Lemma signature w U v E : venv_add_induct venv_empty (decl w U v) = Some E ->
  Base E w /\ venv_constants E nameF = Some (fSig w U v).
Proof. intro add. cbn in add. inversion add; subst E. split; [constructor|]; reflexivity. Qed.

Print Assumptions index_eq.
Print Assumptions tb.
Print Assumptions tc.
Print Assumptions tm.
Print Assumptions tminor.
Print Assumptions trec.
Print Assumptions bind_typed.
Print Assumptions f_typed.
Print Assumptions applied.
Print Assumptions tcall.
Print Assumptions tbranch.
Print Assumptions declaration_wf.
Print Assumptions history.
Print Assumptions signature.
