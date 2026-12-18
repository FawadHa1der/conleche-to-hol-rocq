(** Constructor patterns and proof irrelevance.
    A proposition B with two constructors L and R is harmless. A single
    observer out : B -> Sort (u+2) with two distinct computation rules
    can equate their results. This uses only the pinned Rocq port's
    declarative VInductDeclWF predicate. *)
From Stdlib Require Import List NArith Arith.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping
  TypingLemmas PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import TraceCollapse TraceBoundary CollapseExact
  PureMoreTransport PullTrace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Module Branches.

Definition nameB := NameNum NameAnon 0%N.
Definition nameL := NameNum NameAnon 1%N.
Definition nameR := NameNum NameAnon 2%N.
Definition nameF := NameNum NameAnon 3%N.

Definition B := VConst nameB [].
Definition L := VConst nameL [].
Definition R := VConst nameR [].
Definition u := VLParam 0.
Definition target := VSort (VLSucc (VLSucc u)).
Definition out := VConst nameF [u].

Definition bSig := Build_VConstant 0 (VSort VLZero).
Definition cSig := Build_VConstant 0 B.
Definition fSig := Build_VConstant 1 (VForallE B target).
Definition bVal := Build_VConstVal bSig nameB.
Definition lVal := Build_VConstVal cSig nameL.
Definition rVal := Build_VConstVal cSig nameR.
Definition fVal := Build_VConstVal fSig nameF.

Definition branch x result := Build_VDefEq 1 (VApp out x) result target.
Definition block (rules : list VDefEq) :=
  Build_VInductDecl 0 0 [Build_VInductiveType bVal [lVal; rVal]] [fVal] rules.

Record Signature E : Prop := {
  b_known : venv_constants E nameB = Some bSig;
  l_known : venv_constants E nameL = Some cSig;
  r_known : venv_constants E nameR = Some cSig;
  f_known : venv_constants E nameF = Some fSig
}.

Lemma out_typed E (h : Signature E) :
  VHasType E 1 [] out (VForallE B target).
Proof.
  exact (@VHasType_const E 1 [] nameF fSig [u] (f_known h)
    (Forall_cons u (Nat.lt_0_succ 0) (Forall_nil _)) eq_refl).
Qed.

Lemma constructors_agree E (h : Signature E) : VIsDefEq E 1 [] L R B.
Proof.
  exact (@VDF_proofIrrel E 1 [] B L R
    (@VHasType_const E 1 [] nameB bSig [] (b_known h) (Forall_nil _) eq_refl)
    (@VHasType_const E 1 [] nameL cSig [] (l_known h) (Forall_nil _) eq_refl)
    (@VHasType_const E 1 [] nameR cSig [] (r_known h) (Forall_nil _) eq_refl)).
Qed.

(** All such observers must be constant on these two constructor
    patterns. This argument uses neither injectivity nor normalization. *)
Theorem force_branches E A C :
  VEnvWF E -> Signature E ->
  venv_defeqs E (branch L A) -> venv_defeqs E (branch R C) ->
  VIsDefEq E 1 [] A C target.
Proof.
  intros wf h left right.
  exact (VDF_trans (VDF_symm (VIsDefEq_extra0 wf left))
    (VDF_trans (@VDF_appDF E 1 [] out out L R B target
      (out_typed h) (constructors_agree h)) (VIsDefEq_extra0 wf right))).
Qed.

Definition rules := [branch L (flatten u u); branch R (flatten u VLZero)].
Definition bad := block rules.

Lemma rules_typed E :
  Signature E -> forall df, In df rules -> VDefEqWF E df.
Proof.
  intros h df [<-|[<-|[]]].
  - refine (conj (@VHasType_app E 1 [] out L B target (out_typed h)
      (VIsDefEq_refl_l (constructors_agree h))) (conj (proj1 (flatten_wf E)) _)).
    cbn. tauto.
  - refine (conj (@VHasType_app E 1 [] out R B target (out_typed h)
      (VIsDefEq_refl_r (constructors_agree h))) (conj (proj1 (proj2 (flatten_wf E))) _)).
    cbn. tauto.
Qed.

Lemma block_wf rs :
  (forall E, Signature E -> forall df, In df rs -> VDefEqWF E df) ->
  VInductDeclWF venv_empty (block rs).
Proof.
  intro hr. constructor.
  - intros cv _. reflexivity.
  - cbn. repeat constructor; cbn; intuition discriminate.
  - intros cv [<-|[<-|[<-|[]]]]; reflexivity.
  - intros cv [<-|[]]. split; [eexists; apply VHasType_sort; exact I|exact I].
  - intros E add cv mem.
    pose proof (@venv_add_const_vals_constants venv_empty [bVal] E add bVal
      (or_introl eq_refl)) as hb.
    assert (ok : VConstantWF E cSig).
    { split; [exists VLZero|exact I].
      exact (@VHasType_const E 0 [] nameB bSig [] hb (Forall_nil _) eq_refl). }
    destruct mem as [<-|[<-|[]]]; exact ok.
  - intros E F a b cv [<-|[]].
    pose proof (@venv_add_const_vals_constants venv_empty [bVal] E a bVal
      (or_introl eq_refl)) as hb.
    pose proof (venv_ord_const (venv_add_const_vals_ordered b) hb) as k.
    split; [|cbn; tauto]. eexists. apply VHasType_forallE with (u:=VLZero).
    + exact (@VHasType_const F 1 [] nameB bSig [] k (Forall_nil _) eq_refl).
    + apply VHasType_sort. exact (Nat.lt_0_succ 0).
  - intros E F G a b c. apply hr.
    cbn in a. inversion a; subst E. cbn in b. inversion b; subst F.
    cbn in c. inversion c; subst G. constructor; reflexivity.
Qed.

Lemma bad_wf : VInductDeclWF venv_empty bad.
Proof. exact (@block_wf rules rules_typed). Qed.

Lemma bad_signature E :
  venv_add_induct venv_empty bad = Some E -> Signature E.
Proof. intro h. cbn in h. inversion h; subst E. constructor; reflexivity. Qed.

Lemma bad_derives E :
  venv_add_induct venv_empty bad = Some E -> Derivable E flatten_rule.
Proof.
  intro add. exact (force_branches (proj1 (addInduct_WF VEnvWF_empty bad_wf add))
    (bad_signature add)
    (@addInduct_iotas _ _ _ (branch L (flatten u u)) add (or_introl eq_refl))
    (@addInduct_iotas _ _ _ (branch R (flatten u VLZero)) add
      (or_intror (or_introl eq_refl)))).
Qed.

Lemma legal_unchanged E df U d x :
  Legal E U d x <-> Legal (venv_add_defeq E df) U d x.
Proof.
  revert d. induction x; intro d; cbn; try reflexivity; rewrite IHx1, IHx2; tauto.
Qed.

Theorem bad_exact E U G x y T :
  venv_add_induct venv_empty bad = Some E -> VCtxWF E U G ->
  (VIsDefEq E U G x y T <->
    Legal E U (length G) x /\ Legal E U (length G) y /\ Legal E U (length G) T).
Proof.
  intros add wg.
  pose proof (proj1 (addInduct_WF VEnvWF_empty bad_wf add)) as wf.
  destruct (proj2 (conservative_rules [flatten_rule] wf)
    (fun df h => match h with
    | or_introl e => eq_rect _ (Derivable E) (bad_derives add) _ e
    | or_intror f => False_rect _ f end)) as [wf' [to back]].
  rewrite !(@legal_unchanged E flatten_rule), <-
    (@collapse_exact (venv_add_defeq E flatten_rule) wf' (or_introl eq_refl)
      U G x y T (theory_context to wg)).
  split; [apply to | apply back].
Qed.

Theorem disjoint_patterns_collapse :
  exists E, VEnvDeclsWF [VDInduct bad] E /\
    vdf_lhs (branch L (flatten u u)) <> vdf_lhs (branch R (flatten u VLZero)) /\
    VIsDefEq E 0 [] L R B /\
    (forall U G x y T, VCtxWF E U G ->
      (VIsDefEq E U G x y T <->
        Legal E U (length G) x /\ Legal E U (length G) y /\ Legal E U (length G) T)) /\
    ~ DefEqInjectivity E.
Proof.
  destruct (exists_addInduct bad_wf) as [E add].
  pose proof (bad_signature add) as sg.
  exists E. split.
  - eapply VEnvDeclsWF_decl; [exact (@VDeclWF_induct _ _ _ bad_wf add)|constructor].
  - split; [discriminate |]. split.
    + exact (@VDF_proofIrrel E 0 [] B L R
        (@VHasType_const E 0 [] nameB bSig [] (b_known sg) (Forall_nil _) eq_refl)
        (@VHasType_const E 0 [] nameL cSig [] (l_known sg) (Forall_nil _) eq_refl)
        (@VHasType_const E 0 [] nameR cSig [] (r_known sg) (Forall_nil _) eq_refl)).
    + split; [intros; apply bad_exact; assumption|].
      intro inj.
      pose proof (proj2 (@bad_exact E 0 [] (VSort VLZero) (VSort (VLSucc VLZero))
        (VSort VLZero) add I) (conj I (conj I I))) as eq.
      pose proof (@defeq_sort_inv E inj 0 [] _ _ I (ex_intro _ _ eq) []) as bad_level.
      discriminate.
Qed.

Print Assumptions constructors_agree.
Print Assumptions force_branches.
Print Assumptions bad_wf.
Print Assumptions bad_derives.
Print Assumptions bad_exact.
Print Assumptions disjoint_patterns_collapse.
End Branches.
