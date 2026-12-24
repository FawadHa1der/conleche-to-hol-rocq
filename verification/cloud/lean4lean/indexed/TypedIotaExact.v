(** Precisely the cancellation principle needed to remove the index
    comparison in the Direct singleton theorem. A single large-elimination
    motive detects every possible failure, in any well-formed context. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import IndexedDecl IndexedHistory IndexMismatch TypedIota.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Invert.
Context {E:VEnv} (wf:VEnvWF E) (inj:DefEqInjectivity E) (installed:have E)
  {U:nat} {G:list VExpr} (valid:VCtxWF E U G).

Lemma argument f x A B T :
  VHasType E U G f (VForallE A B) ->
  VHasType E U G (VApp f x) T ->
  VHasType E U G x A /\ VHasType E U G (VApp f x) (vinst0 B x).
Proof.
  intros head app. destruct (VHasType_app_inv wf valid app) as (X & Y & op & arg).
  destruct (VIsDefEqU_forallE_inv wf inj valid (VIsDefEq_uniqU wf inj valid op head))
    as [[u eq] _].
  pose proof (VDF_defeqDF eq arg) as t. exact (conj t (VHasType_app head t)).
Qed.

Lemma required v M m i p T :
  VHasType E U G (direct v M m i (VApp C p)) T ->
  VHasType E U G i prop /\ VHasType E U G p prop /\
  VIsDefEqU E U G (VApp B p) (VApp B i).
Proof.
  intro h.
  destruct (VHasType_app_inv wf valid h) as (A & D & a & major).
  destruct (VHasType_app_inv wf valid a) as (A1 & D1 & b & _).
  destruct (VHasType_app_inv wf valid b) as (A2 & D2 & c & _).
  destruct (VHasType_app_inv wf valid c) as (A3 & D3 & f & _).
  destruct (VHasType_const_inv wf valid f) as (ci & _ & levels & _).
  inversion levels as [|? ? w];subst.
  pose proof (VIsDefEq_refl_l (unfold_head wf installed (G:=G) w)) as rec.
  pose proof (proj2 (argument rec c)) as f1.
  pose proof (proj2 (argument f1 b)) as f2.
  destruct (argument f2 a) as [hi f3].
  pose proof (proj1 (argument f3 h)) as hp.
  cbn in hp. rewrite vliftN_zero in hp.
  pose proof (@VHasType_const E U G nameC (cSig false) [] (knowsC (proj1 installed))
    (Forall_nil _) eq_refl) as ctor.
  pose proof (proj1 (argument ctor major)) as p'.
  exact (conj hi (conj p' (VIsDefEq_uniqU wf inj valid (tc (proj1 installed) p') hp))).
Qed.

Lemma constant_body H :
  VHasType E U (prop :: H) (VLam (VApp B (VBVar 0)) prop)
    (VForallE (VApp B (VBVar 0)) (VSort (VLSucc VLZero))).
Proof.
  pose proof (@VDF_bvar E U _ _ _ (VLookupZero prop H)) as p.
  exact (VHasType_lam (VHasType_app (tb (proj1 installed) _) p)
    (VHasType_sort E U _ VLZero I)).
Qed.

Lemma identity_minor : VHasType E U G id_minor (vinst0 (minor false) sort_motive).
Proof.
  pose proof (@VDF_bvar E U _ _ _ (VLookupZero prop G)) as p.
  pose proof (tc (proj1 installed) p) as c.
  pose proof (VDF_appDF (VDF_beta (constant_body (prop::G)) p) c) as first.
  pose proof (VDF_beta (VHasType_sort E U _ VLZero I) c) as second.
  exact (VHasType_lam (VHasType_sort E U G VLZero I)
    (VDF_defeqDF (VDF_symm (VDF_trans first second)) p)).
Qed.

Lemma probe i p :
  VHasType E U G i prop -> VHasType E U G p prop ->
  VIsDefEqU E U G (VApp B p) (VApp B i) ->
  VHasType E U G (test i p) prop.
Proof.
  intros hi hp e.
  pose proof (VIsDefEqU_of_l wf inj valid e (VHasType_app (tb (proj1 installed) _) hp)) as eq.
  pose proof (VDF_defeqDF eq (tc (proj1 installed) hp)) as major.
  pose proof (@VHasType_const E U G nameF (fSig false 1 (VLParam 0))
    [VLSucc VLZero] (proj1 (proj2 installed))
    (Forall_cons (VLSucc VLZero) I (Forall_nil _)) eq_refl) as f.
  pose proof (VHasType_lam (VHasType_sort E U G VLZero I) (constant_body G)) as M.
  pose proof (VHasType_app (VHasType_app (VHasType_app f M) identity_minor) hi) as partial.
  cbn in partial. rewrite vliftN_zero in partial.
  pose proof (VHasType_app partial major) as t.
  cbn in t. rewrite vinst_vliftN, !vliftN_zero in t.
  pose proof (VDF_beta (constant_body G) hi) as head. cbn in head. rewrite !vliftN_zero in head.
  pose proof (VDF_appDF head major) as first.
  pose proof (VDF_beta (VHasType_sort E U _ VLZero I) major) as second.
  exact (VDF_defeqDF (VDF_trans first second) t).
Qed.

Lemma id_beta p : VHasType E U G p prop -> VIsDefEq E U G (VApp id_minor p) p prop.
Proof.
  intro h. pose proof (VDF_beta (@VDF_bvar E U _ _ _ (VLookupZero prop G)) h) as e.
  cbn in e. now rewrite vliftN_zero in e.
Qed.

Theorem probe_exact i p :
  VHasType E U G i prop -> VHasType E U G p prop ->
  VIsDefEqU E U G (VApp B p) (VApp B i) ->
  (VIsDefEq E U G (test i p) (VApp id_minor p) prop <-> VIsDefEqU E U G i p).
Proof.
  intros hi hp e. pose proof (probe hi hp e) as t.
  split.
  - intro q. pose proof (supplied wf inj installed valid t) as x.
    exists prop. exact (VDF_trans (VDF_symm (id_beta hi))
      (VDF_trans (VDF_symm x) (VDF_trans q (id_beta hp)))).
  - exact (TypedIota.field wf inj installed valid t).
Qed.

Definition cancels := forall i p, VHasType E U G i prop -> VHasType E U G p prop ->
  VIsDefEqU E U G (VApp B p) (VApp B i) -> VIsDefEqU E U G i p.
Definition computes := forall v M m i p T,
  VHasType E U G (direct v M m i (VApp C p)) T ->
  VIsDefEq E U G (direct v M m i (VApp C p)) (VApp m p) T.

Theorem cancellation_iff : computes <-> cancels.
Proof.
  split.
  - intros all i p hi hp e. apply (probe_exact hi hp e).
    exact (all _ _ _ _ _ _ (probe hi hp e)).
  - intros ok v M m i p T h. destruct (required h) as (hi & hp & e).
    exact (TypedIota.field wf inj installed valid h (ok i p hi hp e)).
Qed.
End Invert.

Print Assumptions argument.
Print Assumptions required.
Print Assumptions constant_body.
Print Assumptions identity_minor.
Print Assumptions probe.
Print Assumptions id_beta.
Print Assumptions probe_exact.
Print Assumptions cancellation_iff.
