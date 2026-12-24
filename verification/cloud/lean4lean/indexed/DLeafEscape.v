(** A counterexample to treating an arbitrary proposition as a rigid
    source atom. Application of a dependent cell escapes the formula
    grammar at the first step, despite the injectivity of denote. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows Universal LabelledProgram PrefixMatchBridge
  PrefixMatchStream BodyChecks DLeafAlgebra DLeafSimple DLeafPattern.
From Joint Require DLeafDecide.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition context a := [denote a;denote (quantify a)].
Definition test : tm tree := app (var 1) (var 0).
Definition residual a :=
  VForallE (pred a) (VApp (VBVar 0) (VBVar 1)).

Theorem simple_miss bit T :
  ~ typed (compatible bit) [leaf 0;leaf 1] test T.
Proof.
  intro d. pose proof (DLeafDecide.computes d). discriminate.
Qed.

Section History.
Context {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E).
Let wf := VEnvDeclsWF_to_VEnvWF (PrefixMatchBridge.history state).
Let inj := safe state.

Lemma valid a : VCtxWF E 0 (context a).
Proof.
  exact (vctx_cons (vctx_cons (I:VCtxWF E 0 []) (proposition formed state (quantify a) _))
    (proposition formed state a _)).
Qed.

Lemma available a :
  VHasType E 0 (context a) (VApp (VBVar 1) (VBVar 0)) (residual a).
Proof.
  pose proof (@VDF_bvar E 0 _ _ _ (VLookupSucc (denote a)
    (VLookupZero (denote (quantify a)) []))) as fn.
  pose proof (@VDF_bvar E 0 _ _ _ (VLookupZero (denote a) [denote (quantify a)])) as arg.
  unfold vlift in fn,arg. rewrite !DLeafAlgebra.stable in fn. rewrite DLeafAlgebra.stable in arg.
  change (VHasType E 0 (context a) (VBVar 1) (VForallE (denote a) (tail a))) in fn.
  pose proof (VHasType_app fn arg) as h.
  unfold tail,pred,vinst0 in h. cbn [vinst] in h. rewrite DLeafPattern.fixed in h.
  exact h.
Qed.

Theorem escape a :
  VExprWF E 0 (context a) (VApp (VBVar 1) (VBVar 0)) /\
  forall u, ~ VHasType E 0 (context a) (VApp (VBVar 1) (VBVar 0)) (denote u).
Proof.
  split;[exact (ex_intro _ _ (available a))|].
  intros u ty. exact (tail_apart formed state (valid a)
    (VIsDefEq_uniqU wf inj (valid a) (available a) ty)).
Qed.
End History.

Print Assumptions simple_miss.
Print Assumptions valid.
Print Assumptions available.
Print Assumptions escape.
