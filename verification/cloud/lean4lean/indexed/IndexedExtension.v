(** The indexed singleton preserves all four fields of DefEqInjectivity,
    at any legal motive level, above any prior well-formed injective
    environment. This is a theorem about the declarative update. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Injectivity PureMoreTransport RuleReplacement
  BlockWeakening IndexedDecl IndexedHistory IndexedDelta.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition ordinary A w U v F :=
  exists M N,
    VDeclWF A (VDAxiom (Build_VConstVal bSig nameB)) M /\
    VDeclWF M (VDAxiom (Build_VConstVal (cSig w) nameC)) N /\
    VDeclWF N (VDDef (definition w U v)) F.

Theorem extension A E w U v :
  VEnvWF A -> vlevel_wf U v -> venv_add_induct A (decl w U v) = Some E ->
  VDeclWF A (VDInduct (decl w U v)) E /\
  (exists F, ordinary A w U v F /\ SameTheory F E) /\
  (DefEqInjectivity A -> DefEqInjectivity E).
Proof.
  intros wf wv add.
  pose proof (independent_block (declaration_wf w wv) add) as ok.
  pose proof (@VDeclWF_induct _ _ _ ok add) as step.
  pose proof (proj1 (VDeclWF_wf wf step)) as we.
  split; [exact step|].
  unfold venv_add_induct in add.
  destruct (venv_add_const_vals A (ind_type_consts (decl w U v))) as [M|] eqn:a; [|discriminate].
  destruct (venv_add_const_vals M (ind_ctor_consts (decl w U v))) as [N|] eqn:b; [|discriminate].
  destruct (venv_add_const_vals N (vid_recs (decl w U v))) as [P|] eqn:c; [|discriminate].
  injection add as <-.
  assert (tyB : VConstantWF A bSig) by
    (exact (@vid_wf_types _ _ ok (Build_VConstVal bSig nameB) (or_introl eq_refl))).
  assert (tyC : VConstantWF M (cSig w)) by
    (exact (@vid_wf_ctors _ _ ok M a (Build_VConstVal (cSig w) nameC) (or_introl eq_refl))).
  assert (x : venv_add_const A nameB bSig = Some M).
  { cbn in a. destruct (venv_add_const A nameB bSig); assumption || discriminate. }
  assert (y : venv_add_const M nameC (cSig w) = Some N).
  { cbn in b. destruct (venv_add_const M nameC (cSig w)); assumption || discriminate. }
  assert (z : venv_add_const N nameF (fSig w U v) = Some P).
  { cbn in c. destruct (venv_add_const N nameF (fSig w U v)); assumption || discriminate. }
  pose proof (@VEnvWF_add_const A _ _ _ wf tyB x) as wm.
  pose proof (@VEnvWF_add_const M _ _ _ wm tyC y) as wn.
  assert (h : Base N w) by (constructor;
    [exact (venv_ord_const (venv_add_const_ordered _ _ _ y) (venv_add_const_lookup_self _ _ _ x))
    |exact (venv_add_const_lookup_self _ _ _ y)]).
  pose proof (definition_typed h wv) as ty.
  assert (hp : Base P w) by (constructor; apply (venv_ord_const (venv_add_const_ordered _ _ _ z));
    [exact (knowsB h)|exact (knowsC h)]).
  destruct (@replacement N P (definition w U v) (rule w U v) wn ty z we
    (fun R wr => @iota_iff_delta (venv_add_defeq P R) w U v
      (@Build_Base (venv_add_defeq P R) w (knowsB hp) (knowsC hp)) wv
      (venv_add_const_lookup_self _ _ _ z) (VEnvWF_closed wr))) as [same inj].
  split.
  - exists (venv_add_defeq P (expansion w U v)). split; [|exact same].
    exists M,N. split; [exact (@VDeclWF_axiom _ _ (Build_VConstVal bSig nameB) tyB x)|].
    split; [exact (@VDeclWF_axiom _ _ (Build_VConstVal (cSig w) nameC) tyC y)|exact (@VDeclWF_def _ _ _ ty z)].
  - intro i. exact (inj (@DefEqInjectivity_add_const M _ _ _ wm
      (@DefEqInjectivity_add_const A _ _ _ wf i tyB x) tyC y)).
Qed.

Corollary indexed_injective w U v E :
  vlevel_wf U v -> venv_add_induct venv_empty (decl w U v) = Some E ->
  DefEqInjectivity E.
Proof.
  intros wv add. exact (proj2 (proj2 (extension VEnvWF_empty wv add)) empty_injectivity).
Qed.

Print Assumptions extension.
Print Assumptions indexed_injective.
