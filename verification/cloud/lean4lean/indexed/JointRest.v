(** If a successful run leaves work behind, only a demanded major
    changes. The rest of the weak-head spine survives verbatim. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping
  TypingLemmas StrongTyping PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader
  PrefixMatch PrefixMatchBridge PrefixMatchStream PrefixMatchInst PrefixMatchDelta
  RunHeadDelta RunHeadReflect TypedIotaBridge NestedCore NestedStuck
  LimitDecl LimitGate TwinTyped TwinStep TwinCore WrappedRunPattern.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import JointPatterns.
From Joint Require Import JointNormal.

Inductive repair (ds:environment) : VExpr -> VExpr -> Prop :=
| inside f a b : demand ds f -> path ds a b -> still ds b ->
    repair ds (VApp f a) (VApp f b)
| surplus f g x : repair ds f g -> repair ds (VApp f x) (VApp g x).

Definition completed ds y :=
  exists z, still ds z /\ (y = z \/ repair ds y z).

Lemma lifted ds f g a : path ds f g -> path ds (VApp f a) (VApp g a).
Proof.
  induction 1 as [|x y _ ih step];[exact VRTC_rfl|exact (VRTC_tail ih (fn a step))].
Qed.

Lemma forced ds f a b : demand ds f -> path ds a b -> path ds (VApp f a) (VApp f b).
Proof.
  intros d p. induction p as [|x y _ ih step];[exact VRTC_rfl|exact (VRTC_tail ih (arg d step))].
Qed.

Lemma finish ds y z : y = z \/ repair ds y z -> path ds y z.
Proof.
  intros [->|h];[exact VRTC_rfl|]. induction h.
  - now apply forced.
  - now apply lifted.
Qed.

Lemma outline ds y z : repair ds y z ->
  root y = root z /\ width y = width z /\ 4 <= width z /\
  (root z = Some nameF -> 5 <= width z).
Proof.
  induction 1 as [f a b h p nf|f g x _ ih].
  - destruct h as [[_ (us & M & m & i & ->)]|[_ (us & M & l & r & i & ->)]];
      cbn [root width partial binary];repeat split;try lia;discriminate.
  - cbn [root width]. intuition lia.
Qed.

Lemma narrow ds y z : y = z \/ repair ds y z -> width z < 4 -> y = z.
Proof. intros [h|h];[auto|]. pose proof (outline h). lia. Qed.

Lemma fresh ds y : still ds y -> completed ds y.
Proof. intro h. exists y. auto. Qed.

Lemma prepend ds f a b :
  demand ds f -> path ds a b -> still ds b ->
  (forall us M m i vs P, f = partial us M m i -> b <> cons vs P) ->
  (forall us M l r i c vs, f = binary us M l r i -> b <> atom c vs) ->
  still ds (VApp f b) /\ repair ds (VApp f a) (VApp f b).
Proof.
  intros head steps nf single twin. split;[|now constructor].
  intros z step. inversion step;subst.
  - eapply (asked head);eassumption.
  - eapply nf;eassumption.
  - destruct head as [[_ (?&?&?&?&q)]|[_ (?&?&?&?&?&q)]];discriminate.
  - exact (single _ _ _ _ _ _ eq_refl eq_refl).
  - exact (twin _ _ _ _ _ _ _ eq_refl eq_refl).
Qed.

Lemma extra ds x y a : still ds y -> repair ds x y ->
  still ds (VApp y a) /\ repair ds (VApp x a) (VApp y a).
Proof.
  intros nf h. split;[|now apply surplus].
  assert (r : room ds y 1).
  { destruct (outline h) as (_ & _ & size & more).
    split;[intros A b ->;cbn [width] in size;lia|]. split;[auto|]. intros _ eq. left. now apply more. }
  exact (proj1 (next a nf r)).
Qed.

From Joint Require Import NestedActive.
Lemma apps ds ps d xs : forall f X Y, read ps d f = Some X ->
  still ds Y -> repair ds X Y -> forall Z, read ps d (core_apps f xs) = Some Z ->
  completed ds Z.
Proof.
  induction xs as [|a xs ih]; intros f X Y rd nf fixup Z h.
  - change (read ps d f = Some Z) in h. rewrite rd in h. injection h as <-. exists Y;auto.
  - destruct (@read_prefix ps d xs _ _ h) as [W w].
    cbn [read] in w. rewrite rd in w. destruct (read ps d a) as [A|] eqn:ra;[|discriminate].
    injection w as <-. destruct (extra A nf fixup) as [n p].
    apply (ih (EApp f a) (VApp X A) (VApp Y A));[cbn [read];now rewrite rd,ra|exact n|exact p|exact h].
Qed.

Print Assumptions lifted.
Print Assumptions forced.
Print Assumptions finish.
Print Assumptions outline.
Print Assumptions narrow.
Print Assumptions fresh.
Print Assumptions prepend.
Print Assumptions extra.
Print Assumptions apps.
