(** A symbolic collapse can simulate both promotion equations.
    Translating the operator explicitly avoids assuming that the
    original context is well formed in the destination. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import GenericRank Unbounded WeakHead Interpret Conservative Promote.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition image (_:Syntax.name) :=
  VLam (projection_type alpha) (projection (VLSucc alpha) 0).

Lemma image_closed c : vclosed (image c).
Proof. cbn; repeat split; lia. Qed.

Theorem promote_in_full F :
  VEnvWF F -> collapsed F -> PureInclusion Promote.E F.
Proof.
  intros wf full W G x y T hg hx hy ht eq.
  assert (sig : realizes Promote.E F image).
  { intros c ci e. apply lookup in e as [-> ->].
    apply (proj2 (full 1 [] _ _ _ I)). cbn. repeat split; lia. }
  assert (laws : realizes_rules Promote.E F image).
  { intros d h. apply rules in h as [->| ->];
      apply (proj2 (full 1 [] _ _ _ I)); cbn; repeat split; lia. }
  pose proof (@interpret_judgment _ image_closed _ _ wf sig laws _ _ _ _ _ eq) as result.
  rewrite (interpret_ctx_free _ hg), (interpret_free _ hx), (interpret_free _ hy),
    (interpret_free _ ht) in result. exact result.
Qed.

Print Assumptions image_closed.
Print Assumptions promote_in_full.
