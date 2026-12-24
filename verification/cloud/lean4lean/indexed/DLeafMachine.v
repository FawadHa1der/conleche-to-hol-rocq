(** Typed arrow programs terminate in the public evaluator, with
    exact source typing and type preservation in the certified world.
    The evaluator itself may use any global declaration list. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows Universal WeakHead LabelledProgram
  CallReader ArrowReader ArrowMachine PrefixMatchBridge PrefixMatchStream
  JointPatterns BodyChecks SwitchKey DecisionChurch SyncSample DLeafSimple.
From Joint Require DLeafRealize JointSafety.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Labels.
Variable bit : nat -> bool.
Definition label_type i := tag_type (bit i).

Lemma labels k : reads [] k label_type (tag bit).
Proof. intro i. unfold label_type,tag. destruct (bit i);reflexivity. Qed.

Lemma scope G t T : typed (compatible bit) G t T -> Arrows.scoped (length G) t.
Proof.
  induction 1;cbn [Arrows.scoped] in *;auto.
  apply nth_error_Some. now rewrite H.
Qed.

Lemma read_scope t k p e : read [] k (emit p t) = Some e -> Arrows.scoped k t.
Proof.
  revert k p e. induction t as [i|a b ih|f jf x jx];intros k p e;
    cbn [emit read Arrows.scoped].
  - destruct (Nat.ltb_spec i k);[auto|discriminate].
  - destruct (read [] k (etch p a));[|discriminate].
    destruct (read [] (S k) (emit (raise p) b)) eqn:ok;[|discriminate].
    intros _. eapply ih. exact ok.
  - destruct (read [] k (emit p f)) eqn:fn;[|discriminate].
    destruct (read [] k (emit p x)) eqn:arg;[|discriminate].
    intros _. split;[eapply jf;exact fn|eapply jx;exact arg].
Qed.

Theorem halts G t T env g : slots g (length G) ->
  typed (compatible bit) G t T ->
  exists f y, whnf f env [] g (emit label_type t) = Accept y.
Proof.
  intros sg source.
  exact (proj2 (ArrowMachine.halting env sg (scope source) (labels _))
    (DLeafRealize.normal source)).
Qed.

Section History.
Context {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E).

Theorem reflects G t T :
  (exists e A, read [] (length G) (emit label_type t) = Some e /\
    read [] (length G) (etch label_type T) = Some A /\
    VHasType E 0 (telescope bit G) e A) <->
  typed (compatible bit) G t T.
Proof.
  split.
  - intros (e & A & term & ty & ok).
    pose proof (read_scope term) as sc.
    rewrite (emit_read (labels _) sc) in term. rewrite (etch_read T (labels _)) in ty.
    injection term as <-. injection ty as <-. exact (proj1 (exact_type bit formed state G t T) ok).
  - intro source. eexists. eexists.
    exact (conj (emit_read (labels _) (scope source)) (conj (etch_read T (labels _))
      (proj2 (exact_type bit formed state G t T) source))).
Qed.

Theorem preserves G t T env g f y : slots g (length G) ->
  typed (compatible bit) G t T -> whnf f env [] g (emit label_type t) = Accept y ->
  exists u, y = emit label_type u /\ typed (compatible bit) G u T /\
    VIsDefEq E 0 (telescope bit G) (labelled (tag bit) t)
      (labelled (tag bit) u) (read_tree (tag bit) T) /\
    VWHNF E 0 (rules ds) (telescope bit G) (labelled (tag bit) u).
Proof.
  intros sg source ok.
  destruct (proj1 (result_image env y sg (scope source) (labels _)) (ex_intro _ _ ok))
    as (u & path & -> & stop).
  pose proof (proj1 (project_result env E 0 (rules ds) (telescope bit G)
    (labelled (tag bit) u) sg (scope source) (labels _))
    (ex_intro _ _ (ex_intro _ _ (conj ok (emit_read (labels _) (label_scope_steps (scope source) path)))))) as rr.
  pose proof (JointSafety.preserve formed state (valid bit formed state G) (proj1 rr)
    (proj2 (exact_type bit formed state G t T) source)) as eq.
  exists u. split;[reflexivity|].
  exact (conj (proj1 (exact_type bit formed state G u T) (VIsDefEq_refl_r eq))
    (conj eq (proj2 rr))).
Qed.

Theorem no_type_for_divergence G t env g :
  slots g (length G) ->
  (forall f, whnf f env [] g (emit label_type t) = Decline OutOfFuel) ->
  ~ VExprWF E 0 (telescope bit G) (labelled (tag bit) t).
Proof.
  intros slots diverges typ. rewrite (@through_term bit t (tag bit) (fun i => eq_refl)) in typ.
  destruct (DLeafSimple.recover formed state typ) as [T source].
  destruct (halts env slots source) as (f & z & ok).
  rewrite diverges in ok. discriminate.
Qed.
End History.
End Labels.

Print Assumptions labels.
Print Assumptions scope.
Print Assumptions read_scope.
Print Assumptions halts.
Print Assumptions reflects.
Print Assumptions preserves.
Print Assumptions no_type_for_divergence.
