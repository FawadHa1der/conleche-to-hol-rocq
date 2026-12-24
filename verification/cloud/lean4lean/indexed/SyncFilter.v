(** The cheap weak-head callback in conversion still forces the
    written index. Padding it changes the conversion cost. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations Inductive
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import Singleton ExecutableIota CallReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream LimitDecl LimitGate TwinStep BodyChecks
  NestedCore IotaRun SwitchKey DecisionChurch SyncTyping SyncSample SyncChoice.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require CrossBase.

Definition conv n x y :=
  defeq_method (checker n ds []) empty_context x y.
Definition arg k c b n := conv n (index k c) (branch_index b).
Definition run n x := whnf_core_method (checker n ds []) true empty_context x.

Lemma cheap k c : forall n, run (S n) (index k c) =
  timed (S k) n (branch_index c).
Proof.
  induction k as [|k ih];intros [|n].
  - reflexivity.
  - destruct c;reflexivity.
  - reflexivity.
  - exact (ih n).
Qed.


Definition resume n x y :=
  let rec := inference_only (checker n ds []) in
  progress <- core_lazy_delta (S n) rec n ds [] empty_context x y ;;
  match progress with
  | ConversionDone ok => Accept ok
  | ConversionStuck a d => core_finish_conversion rec n ds [] empty_context a d
  end.

Definition proof_probe k c b n :=
  core_proof_irrel (inference_only (checker n ds [])) n empty_context (index k c) (branch_index b).

Lemma probe k c b n :
  proof_probe k c b n = if 6 <=? n then Accept None else Decline OutOfFuel.
Proof.
  destruct n as [|[|n]];[reflexivity|destruct k,c;reflexivity|].
  unfold proof_probe,core_proof_irrel.
  assert (i : infer_method (inference_only (checker (S (S n)) ds []))
    empty_context (index k c) = Accept (eT one)) by (destruct k,c;reflexivity).
  rewrite i. destruct n as [|[|[|[|n]]]];reflexivity.
Qed.

Lemma step k c b n :
  arg k c b (S n) =
    if 6 <=? n then
    Syntax.bind (run n (index k c))
      (fun x => resume n x (branch_index b)) else Decline OutOfFuel.
Proof.
  unfold arg,conv. rewrite CrossBase.head_step_eq.
  unfold defeq_step. cbv zeta. set (rec := inference_only _).
  assert (q : core_quick rec n empty_context (index k c) (branch_index b) = Accept None)
    by (destruct k;reflexivity).
  assert (sh : core_true_shortcut rec ds empty_context (index k c) (branch_index b) = Accept false)
    by reflexivity.
  rewrite q,sh. unfold rec. pose proof (probe k c b n) as t.
  unfold proof_probe in t. rewrite t. destruct n as [|n];[reflexivity|].
  destruct (6 <=? S n);reflexivity.
Qed.

Lemma compare k c b n :
  arg k c b n = if Nat.max 7 (3+k) <=? n then Accept (Bool.eqb c b) else Decline OutOfFuel.
Proof.
  destruct n as [|n];[reflexivity|]. rewrite step.
  destruct (le_lt_dec 6 n) as [hi|lo].
  - rewrite (proj2 (Nat.leb_le _ _) hi).
    replace n with (S (5+(n-6))) by lia. rewrite cheap. unfold timed.
    destruct (Nat.leb_spec (S k) (5+(n-6))),
      (Nat.leb_spec (Nat.max 7 (3+k)) (S (S (5+(n-6)))));try lia;destruct c,b;reflexivity.
  - rewrite (proj2 (Nat.leb_gt _ _) lo).
    destruct (Nat.leb_spec (Nat.max 7 (3+k)) (S n));[lia|reflexivity].
Qed.

Definition carrier x := EApp (EConst nameB [one]) x.



Lemma family_step k c b n :
  conv (3+n) (carrier (index k c)) (tag_type b) =
  core_compare_fallback (inference_only (checker (2+n) ds [])) (2+n)
    ds empty_context (carrier (index k c)) (tag_type b).
Proof.
  unfold conv. change (3+n) with (S (2+n)). rewrite CrossBase.head_step_eq.
  unfold defeq_step. cbv zeta. set (rec := inference_only _).
  set (x := carrier _). set (y := tag_type b).
  assert (q : core_quick rec (2+n) empty_context x y = Accept None)
    by (unfold x;destruct k;reflexivity).
  assert (s : core_true_shortcut rec ds empty_context x y = Accept false) by reflexivity.
  assert (p : core_proof_irrel rec (2+n) empty_context x y = Accept None) by reflexivity.
  assert (hx : whnf_core_method rec true empty_context x = Accept x) by reflexivity.
  assert (hy : whnf_core_method rec true empty_context y = Accept y) by reflexivity.
  assert (d : core_lazy_delta (S (2+n)) rec (2+n) ds [] empty_context x y =
    Accept (ConversionStuck x y)) by (unfold x;destruct k;reflexivity).
  rewrite q,s,p,hx,hy. cbn [Syntax.bind]. rewrite d. cbn [Syntax.bind].
  change (compare_after_whnf rec (2+n) ds empty_context x y = core_compare_fallback rec (2+n) ds empty_context x y).
  assert (a : core_alpha_eq x y = false) by (unfold x;destruct k;reflexivity).
  unfold compare_after_whnf. rewrite a. reflexivity.
Qed.

Lemma heads k c b n :
  compare_heads (inference_only (checker (2+n) ds [])) (2+n)
    ds empty_context (carrier (index k c)) (tag_type b) =
    Syntax.bind (arg k c b (2+n)) (fun ok => if ok then Accept true else Accept false).
Proof. destruct k;reflexivity. Qed.

Theorem family k c b f :
  conv f (carrier (index k c)) (tag_type b) =
    if Nat.max 8 (4+k) <=? f then Accept (Bool.eqb c b) else Decline OutOfFuel.
Proof.
  destruct f as [|[|[|n]]];[reflexivity|destruct k;reflexivity|destruct k;reflexivity|].
  change (S (S (S n))) with (3+n).
  rewrite family_step. unfold core_compare_fallback. rewrite heads,compare.
  destruct (Nat.leb_spec (Nat.max 7 (3+k)) (2+n)),
    (Nat.leb_spec (Nat.max 8 (4+k)) (3+n));try lia;destruct c,b;reflexivity.
Qed.

Print Assumptions cheap.
Print Assumptions probe.
Print Assumptions step.
Print Assumptions compare.
Print Assumptions family_step.
Print Assumptions heads.
Print Assumptions family.
