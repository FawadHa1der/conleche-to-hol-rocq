(** Genuine computed guards. A Church selector consumes both labels
    in one batch. Padding it by identities delays the decision without
    changing the result. The unchosen child may diverge. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax EagerPolicy WhnfPolicy Checker SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import CallReader ArrowReader ArrowMachine TwinStep TwinCore
  BodyChecks Arrows WeakHead LabelledProgram.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import ExecutableIota NestedCore NestedPlan MixedReflect
  LimitDecl LimitGate TwinTyped SwitchKey SwitchTree SwitchImage ReadSubWhnf DecisionPaint.
From Joint Require Reopen.
From Joint Require Import DecisionCost.
From Joint Require Import ReadSubBeta JointPatterns JointNormal JointRest
  JointRoute JointPublic DecisionTree.
From Joint Require Import DecisionActive DecisionTrace.
From Joint Require Reduction.
Import Arrows.

Definition ident : tm tree := lam (leaf 0) (var 0).
Definition choose b : tm tree :=
  app (app (lam (leaf 0) (lam (leaf 1) (var (side b 1 0)))) (var 0)) (var 1).
Definition flag b : tm tree := var (side b 0 1).
Fixpoint wait n t := match n with 0 => t | S k => app ident (wait k t) end.
Definition forever := Arrows.label (fun _ : unit => leaf 0) Reduction.omega.
Definition stuck := app ident ident.

Lemma ballot b : ends (choose b) (flag b).
Proof.
  split.
  - eapply VRTC_head;[apply labelled_spine,labelled_head|].
    eapply VRTC_head;[apply labelled_head|]. destruct b;exact VRTC_rfl.
  - intros z s. inversion s.
Qed.

Lemma padded t u n : ends t u -> ends (wait n t) u.
Proof.
  intros [path nf]. split;[|exact nf]. induction n as [|n ih];[exact path|].
  exact (VRTC_head (labelled_head (leaf 0) (var 0) (wait n t)) ih).
Qed.

Lemma ticks p b n : clock p (wait n (choose b)) (flag b) (S n).
Proof.
  split;[apply padded,ballot|].
  assert (step : forall ps g k,
    core (S k) ds ps g (test p (wait n (choose b))) = timed (S n) k (test p (flag b))).
  { induction n as [|n ih];intros ps g [|k].
    - reflexivity.
    - destruct b;reflexivity.
    - reflexivity.
    - exact (ih ps g k). }
  intros ps g k. rewrite DecisionCost.finish;[exact (step ps g k)|].
  rewrite step. unfold timed. destruct (_ <=? _);[right|now left].
  eexists. split;[reflexivity|]. destruct b;split;reflexivity.
Qed.

Lemma never_returns : ~wh_halts (forget forever).
Proof.
  unfold forever,forget. rewrite roundtrip, (halts_exact venv_empty 0 vpat_empty []).
  intros [Y [r nf]]. exact (all_omega_diverges r nf).
Qed.

Definition good := bundle (program_at ident).
Definition bad := bundle (program_at forever).
Definition launch b n := ask (wait n (choose b)) (side b good bad) (side b bad good).
Definition miss_case := ask stuck bad bad.
Definition miss_result := ask ident bad bad.
Definition leaves := Batched.leaves.
Definition assignment (_:nat) := VSort VLZero.
Lemma context : slots empty_context 0.
Proof. intros i h. lia. Qed.
Lemma leaf_read : reads [] 0 leaves assignment.
Proof. intro i; reflexivity. Qed.

Lemma scope b n : valid 0 (launch b n).
Proof.
  assert (s : Arrows.scoped 2 (wait n (choose b))).
  { induction n;[destruct b;cbn;intuition lia|]. split;[change (0 < 3);lia|assumption]. }
  split;[assumption|]. destruct b;cbn;intuition lia.
Qed.

Lemma lazy b n : trace [] empty_context leaves (launch b n) (3+n)
    (emit leaves ident) (emit leaves ident).
Proof.
  replace (3+n) with (2+Nat.max (S n) 1) by lia.
  eapply selected with (b:=b);[exact (ticks leaves b n)|destruct b;reflexivity|].
  replace (side b (side b good bad) (side b bad good)) with good by (destruct b;reflexivity).
  apply static. intros [|k];reflexivity.
Qed.

Theorem boundary b n f :
  whnf f ds [] empty_context (compile leaves (launch b n)) = timed (3+n) f (emit leaves ident).
Proof. exact (DecisionTrace.exact_cost context leaf_read (lazy b n) (scope b n) f). Qed.

Theorem spin l r : ~terminates (ask forever l r).
Proof.
  intro h. inversion h;subst;apply never_returns; apply ends_iff;eauto.
Qed.

Lemma mismatch : trace [] empty_context leaves miss_case 3
    (compile leaves miss_case) (compile leaves miss_result).
Proof.
  apply (@blocked [] empty_context leaves stuck bad bad ident 1);[|reflexivity].
  split.
  - split;[eapply VRTC_head;[apply labelled_head|exact VRTC_rfl]|intros z s;inversion s].
  - intros ps g [|k];reflexivity.
Qed.

Theorem distinct :
  whnf 3 ds [] empty_context (compile leaves miss_case) = Accept (compile leaves miss_case) /\
  read [] 0 (compile leaves miss_case) <> read [] 0 (compile leaves miss_result).
Proof.
  assert (ok : valid 0 miss_case) by (cbn;intuition lia).
  split;[exact (DecisionTrace.exact_cost context leaf_read mismatch ok 3)|discriminate].
Qed.

Print Assumptions ballot.
Print Assumptions padded.
Print Assumptions ticks.
Print Assumptions never_returns.
Print Assumptions context.
Print Assumptions leaf_read.
Print Assumptions scope.
Print Assumptions lazy.
Print Assumptions boundary.
Print Assumptions spin.
Print Assumptions mismatch.
Print Assumptions distinct.
