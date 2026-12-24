(** Three independent level expressions on the dual recursor, selector,
    and constructor. The criterion is for derivability at some type
    in an arbitrary valid context, with unrestricted dependent motive. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import GenericRank PrefixMatchBridge PrefixMatchStream LimitDecl
  LimitHistory LimitTelescope LimitDependent LimitGate TwinTyped TwinHead TwinStep TwinSpectrumOpen.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Indices.
Context {E:VEnv} (wf:VEnvWF E) (inj:DefEqInjectivity E)
  {U:nat} {G:list VExpr} (ctx:VCtxWF E U G).

Lemma type_tag b v : vlevel_wf U v -> VHasType E U G (tag b v) (T v).
Proof.
  intro wv. pose proof (Forall_cons v wv (Forall_nil _)) as ls.
  destruct b.
  - exact (VIsDefEq_weak0 G (VEnvWF_closed wf) (VIsDefEq_instL ls (@tp E []))).
  - exact (VIsDefEq_weak0 G (VEnvWF_closed wf) (VIsDefEq_instL ls (@tq E []))).
Qed.

Lemma level_tag b v w :
  vlevel_wf U v -> vlevel_wf U w -> vlevel_equiv v w ->
  VIsDefEq E U G (tag b v) (tag b w) (T v).
Proof.
  intros a d e. apply (VIsDefEq_eqUpToLevels wf ctx (type_tag b a)).
  destruct b; repeat constructor; assumption.
Qed.

Theorem tags i b j v :
  VIsDefEqU E U G (tag i j) (tag b v) <->
  vlevel_wf U j /\ vlevel_wf U v /\ vlevel_equiv v j /\
  (i = b \/ vlevel_equiv v VLZero).
Proof.
  split.
  - intros [A eq].
    destruct (VIsDefEq_levelWF eq (VCtxWF_levelWF wf ctx)) as [x [y _]].
    assert (wj:vlevel_wf U j) by (destruct i;exact (proj1 x)).
    assert (wv:vlevel_wf U v) by (destruct b;exact (proj1 y)).
    pose proof (VIsDefEq_uniqU wf inj ctx (type_tag i wj) eq) as h.
    pose proof (VIsDefEq_uniqU wf inj ctx eq (type_tag b wv)) as k.
    destruct (proj1 (VIsDefEqU_forallE_inv wf inj ctx (VIsDefEqU_trans wf inj ctx h k)))
      as [s sep].
    pose proof (defeq_sort_inv inj ctx (ex_intro _ _ sep)) as jv.
    split; [exact wj|]. split; [exact wv|]. split;[exact (vlevel_equiv_symm jv)|].
    pose proof (VIsDefEq_trans_l wf inj ctx (level_tag i wv wj (vlevel_equiv_symm jv)) eq) as same.
    destruct i,b; [left;reflexivity| | |left;reflexivity]; right.
    + exact (proj2 (proj1 (open_exact wf inj v ctx) (ex_intro _ _ same))).
    + exact (proj2 (proj1 (open_exact wf inj v ctx) (ex_intro _ _ (VDF_symm same)))).
  - intros [wj [wv [vj either]]]. exists (T v).
    refine (VDF_trans (VDF_symm (level_tag i wv wj vj)) _).
    destruct either as [->|z];[exact (type_tag b wv)|].
    pose proof (VIsDefEq_weak0 G (VEnvWF_closed wf) (proj2 (projections_exact wf inj wv) z)) as same.
    destruct i,b; [exact (type_tag true wv)|exact same|exact (VDF_symm same)|exact (type_tag false wv)].
Qed.
End Indices.

Definition inputs E U G v M l r :=
  VHasType E U G M (VForallE (T v) (VForallE (VApp (B v) (VBVar 0)) (VSort VLZero))) /\
  VHasType E U G l (VApp (VApp M (P v)) (L v)) /\
  VHasType E U G r (VApp (VApp M (Q v)) (R v)).

Section Dual.
Context {ds:environment} {tr:list VDecl} {E:VEnv}
  (formed:chunks ds) (state:certified ds tr E) (hit:find_decl nameF ds = Some small)
  {U:nat} {G:list VExpr} (ctx:VCtxWF E U G).
Let wf := VEnvDeclsWF_to_VEnvWF (PrefixMatchBridge.history state).
Let inj := safe state.

Lemma matching v M l r b : vlevel_wf U v -> inputs E U G v M l r ->
  VExprWF E U G (spine v M l r (tag b v) (leaf b v)).
Proof.
  intros wv [m [a c]].
  destruct (recorded formed state hit) as [base [head _]].
  pose proof (@VHasType_const E U G nameF _ [v] head
    (Forall_cons v wv (Forall_nil _)) eq_refl) as ft.
  pose proof (VHasType_app ft m) as f1. cbn in f1. rewrite !vliftN_zero in f1.
  pose proof (VHasType_app f1 a) as f2. cbn in f2. rewrite vinst_vliftN,vliftN_zero in f2.
  pose proof (VHasType_app f2 c) as f3. cbn in f3.
  pose proof (VHasType_app f3 (@type_tag E wf U G b v wv)) as f4.
  cbn in f4. rewrite vliftN_zero in f4.
  eexists. exact (VHasType_app f4 (@constructor_type E base U G b v wv)).
Qed.

Theorem exact_call v M l r i j b w :
  VExprWF E U G (spine v M l r (tag i j) (leaf b w)) <->
  inputs E U G v M l r /\
  vlevel_wf U v /\ vlevel_wf U j /\ vlevel_wf U w /\
  vlevel_equiv v j /\ vlevel_equiv v w /\
  (i = b \/ vlevel_equiv v VLZero).
Proof.
  destruct (recorded formed state hit) as [base [head _]].
  split.
  - intros [A ty].
    destruct (telescope wf inj head ctx ty) as (wv & m & a & c & _ & ht & _).
    destruct (computes formed state hit ctx ty) as [vw [same _]].
    destruct (proj1 (tags wf inj ctx i b j v) same) as [wj [_ [vj either]]].
    assert (ww : vlevel_wf U w).
    { destruct b;destruct (VHasType_const_inv wf ctx ht) as (? & _ & q & _);
        inversion q;assumption. }
    exact (conj (conj m (conj a c)) (conj wv (conj wj (conj ww (conj vj (conj vw either)))))).
  - intros (args & wv & wj & ww & vj & vw & either).
    destruct (matching b wv args) as [A ty].
    destruct (VHasType_app_inv wf ctx ty) as (X & Y & f & t).
    destruct (VHasType_app_inv wf ctx f) as (Z & H & op & it).
    destruct (proj2 (tags wf inj ctx i b j v) (conj wj (conj wv (conj vj either)))) as [R eq].
    pose proof (VIsDefEq_trans_l wf inj ctx it (VDF_symm eq)) as arg.
    pose proof (VIsDefEq_trans_l wf inj ctx f (VDF_appDF op arg)) as fn.
    pose proof (VIsDefEq_trans_l wf inj ctx t (change_level base b wv ww vw)) as maj.
    eexists. exact (VIsDefEq_refl_r (VDF_appDF fn maj)).
Qed.
End Dual.

Print Assumptions type_tag.
Print Assumptions level_tag.
Print Assumptions tags.
Print Assumptions matching.
Print Assumptions exact_call.
