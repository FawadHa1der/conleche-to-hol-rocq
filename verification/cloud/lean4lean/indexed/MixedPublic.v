(** Exact public behavior for Direct and dual together. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax EagerPolicy WhnfPolicy Checker SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader ArrowMachine
  PrefixMatch PrefixMatchBridge PrefixMatchStream RunHeadDelta RunHeadMachine
  RunHeadReflect TypedIotaBridge NestedCore NestedPlan PrefixMatchInst NestedStuck
  FamilyStream NestedLoop NestedActive NestedReflect.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import ReadSubBeta NestedPublic MixedLoop MixedLookup MixedReflect.

Definition reflected ds E := forall ps g d e X f y, slots g d ->
  read ps d e = Some X -> whnf f ds ps g e = Accept y ->
  exists min Y, 0 < min <= f /\
  (forall j, whnf j ds ps g e = timed min j y) /\
  read ps d y = Some Y /\
  (forall G, VWHNF E (length ps) vpat_empty G Y /\
    forall T, VCtxWF E (length ps) G -> VHasType E (length ps) G X T ->
      VIsDefEq E (length ps) G X Y T).

Section Success.
Context {ds:environment} {tr:list VDecl} {E:VEnv} (formed:chunks ds)
  (state:certified ds tr E) (subset:allowed ds).

Theorem rectangle ps g d e X r k y : slots g d -> read ps d e = Some X ->
  machine ds ps g r k e = Accept y ->
  settled y /\ @preserves E ps d e y /\
  exists b, 0 < turns b <= r /\ need b <= k /\
  forall s j, machine ds ps g s j e =
    if (turns b <=? s) && (need b <=? j) then Accept y else Decline OutOfFuel.
Proof.
  intros local rd run.
  destruct (@rounds ds ps g tr E d formed state k
    (@cores ds ps g tr E d formed state subset local k) r e X y rd run)
    as (nf & _ & eq & b & pos & done).
  pose proof (NestedPlan.loop pos done) as cost.
  split;[exact nf|]. split;[exact eq|]. exists b.
  unfold machine in run. rewrite cost in run.
  destruct (Nat.leb_spec (turns b) r),(Nat.leb_spec (need b) k);try discriminate.
  exact (conj (conj pos H) (conj H0 cost)).
Qed.

Theorem public : reflected ds E.
Proof.
  intros ps g d e X [|k] y local rd run;[discriminate|].
  unfold whnf in run. rewrite (read_supported rd ds) in run.
  destruct (@rectangle ps g d e X limit k y local rd run)
    as (nf & path & b & [_ cap] & depth & cost).
  destruct (path _ rd) as [Y [r eq]]. exists (S (need b)),Y. split;[lia|]. split.
  - intros [|j];[reflexivity|]. unfold whnf. rewrite (read_supported rd ds).
    specialize (cost limit j). rewrite (proj2 (Nat.leb_le _ _) cap) in cost. exact cost.
  - split;[exact r|]. intro G. split;[|exact (eq G)].
    exact (proj2 (@read_normal_iff ps d E (length ps) G y Y r) (settled_raw nf)).
Qed.
End Success.

Theorem with_dual ds tr E : chunks ds -> certified ds tr E ->
  find_decl (rec_name owner) ds = Some (recAt Direct true) -> reflected ds E.
Proof. intros a b c. exact (public a b (with_direct b c)). Qed.

Print Assumptions rectangle.
Print Assumptions public.
Print Assumptions with_dual.
