(** The beta/delta sweep never relates these open indices, at any
    budget. They agree by function eta. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Singleton ExecutableIota CallReader ConvertSweep WeakHead
  PureMoreTransport IndexedDecl IndexedHistory IndexedExtension IndexMismatch
  Injectivity TypedIota TypedIotaExact OpenIota OpenIotaHistory Conservative StratChain.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition endo := EPi NameAnon BDefault Singleton.prop Singleton.prop.
Definition observer := EPi NameAnon BDefault endo Singleton.prop.
Definition local := push_binding (push_binding empty_context endo None) observer None.
Definition supplied := EApp (EBVar 0) (EBVar 1).
Definition actual := EApp (EBVar 0)
  (ELam NameAnon BDefault Singleton.prop (EApp (EBVar 2) (EBVar 0))).
Definition program := direct_test supplied actual.

Theorem misses ds ps k : meet k ds ps supplied actual = false.
Proof. induction k;[reflexivity|exact IHk]. Qed.

Definition fn := VForallE prop prop.
Definition higher := VForallE fn prop.
Definition telescope := [higher;fn].
Definition i := VApp (VBVar 0) (VBVar 1).
Definition p := VApp (VBVar 0) (VLam prop (VApp (VBVar 2) (VBVar 0))).

Lemma telescope_valid E : VCtxWF E 0 telescope.
Proof.
  assert (t : forall G, VHasType E 0 G prop (VSort (VLSucc VLZero)))
    by (intro G; exact (VHasType_sort E 0 G VLZero I)).
  assert (tf : forall G, VHasType E 0 G fn
    (VSort (VLIMax (VLSucc VLZero) (VLSucc VLZero))))
    by (intro G; exact (VHasType_forallE (t G) (t _))).
  exact (vctx_cons (vctx_cons (G:=[]) I (tf [])) (VHasType_forallE (tf [fn]) (t _))).
Qed.

Lemma eta E : VIsDefEq E 0 telescope p i prop.
Proof.
  pose proof (@VDF_bvar E 0 _ _ _ (VLookupZero higher [fn])) as x.
  pose proof (@VDF_bvar E 0 _ _ _ (VLookupSucc higher (VLookupZero fn []))) as f.
  exact (VDF_appDF x (VDF_eta f)).
Qed.

Theorem witness E : venv_add_induct venv_empty (decl false 1 (VLParam 0)) = Some E ->
  read [] 2 program = Some (test i p) /\ read [] 2 actual = Some p /\
  VCtxWF E 0 telescope /\ VIsDefEq E 0 telescope (test i p) p prop.
Proof.
  intro add. pose proof (initial add) as state.
  pose proof (telescope_valid E) as ctx.
  pose proof (eta E) as e. pose proof (VIsDefEq_refl_l e) as hp.
  pose proof (VDF_appDF (tb (proj1 (recorded state)) _) e) as eq.
  pose proof (probe (valid state) (injective state) (recorded state) ctx
    (VIsDefEq_refl_r e) hp (ex_intro _ _ eq)) as typed.
  assert (pure : Forall constant_free telescope) by repeat constructor.
  pose proof (open_call add ctx pure (i:=i) (p:=p)
    ltac:(repeat constructor) ltac:(repeat constructor) typed) as value.
  exact (conj eq_refl (conj eq_refl (conj ctx (VDF_trans value (id_beta hp))))).
Qed.

Theorem evaluator :
  whnf 10 (Singleton.block Direct) [] local program = Accept actual.
Proof. reflexivity. Qed.

Theorem public_checked :
  check_defeq 20 (Singleton.block Direct) [] local supplied actual = Accept tt /\
  check_defeq 20 (Singleton.block Direct) [] local program actual = Accept tt.
Proof. split; reflexivity. Qed.

(** Replacing the major index by a different variable is genuinely
    unsafe. A single substitution distinguishes the two variables. *)
Definition vars := [prop;prop].
Definition assign : VSubst := fun n => match n with 0 => Closed.top | _ => strat_bottom end.

Lemma distinguish :
  ~ VIsDefEqU venv_empty 0 vars (VBVar 1) (VBVar 0).
Proof.
  intros [T eq].
  assert (inst : VCtxSubstEq venv_empty 0 [] assign assign vars).
  { refine (VCtxSubstEq_cons _ (VHasType_sort _ _ _ VLZero I) (Closed.top_wf _ _ _)).
    refine (VCtxSubstEq_cons _ (VHasType_sort _ _ _ VLZero I) (strat_bottom_typed _ _ _)).
    constructor. }
  pose proof (VDF_symm (VIsDefEq_substDF VEnvWF_empty (Delta:=[]) (U:=0) I inst eq)) as bad.
  destruct (VIsDefEqU_forallE_inv VEnvWF_empty empty_injectivity (G:=[]) (U:=0) I
    (ex_intro _ _ bad)) as [[u dom] _].
  exact (defeq_sort_forallE_inv empty_injectivity (G:=[]) (U:=0) I
    (ex_intro _ _ (VDF_symm dom))).
Qed.

Theorem wrong E :
  venv_add_induct venv_empty (decl false 1 (VLParam 0)) = Some E ->
  forall v M m T, ~ VHasType E 0 vars
    (direct v M m (VBVar 0) (VApp C (VBVar 1))) T.
Proof.
  intros add v M m T ty. pose proof (initial add) as state.
  assert (ctx : VCtxWF E 0 vars).
  { exact (vctx_cons (vctx_cons (G:=[]) I (VHasType_sort E 0 [] VLZero I))
      (VHasType_sort E 0 [prop] VLZero I)). }
  destruct (required (valid state) (injective state) (recorded state) ctx ty)
    as (_ & _ & eq).
  exact (distinguish (cancel (G:=vars) (P:=VBVar 1) (Q:=VBVar 0) (le_n 1 : vlevel_wf 1 (VLParam 0)) add
    ltac:(repeat constructor) ctx I I eq)).
Qed.

Print Assumptions misses.
Print Assumptions telescope_valid.
Print Assumptions eta.
Print Assumptions witness.
Print Assumptions evaluator.
Print Assumptions public_checked.
Print Assumptions distinguish.
Print Assumptions wrong.
