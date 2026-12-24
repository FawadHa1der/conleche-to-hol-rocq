(** Exact public behavior for readable calls with arbitrarily nested
    Direct reduction. A successful run itself suffices. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax EagerPolicy WhnfPolicy Checker SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory Inductive.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader ArrowMachine
  PrefixMatch PrefixMatchBridge PrefixMatchStream RunHeadDelta RunHeadMachine
  RunHeadReflect TypedIotaBridge NestedCore NestedPlan PrefixMatchInst NestedStuck FamilyStream NestedLoop NestedActive NestedReflect ReadSubBeta.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition machine ds ps g r k := whnf_loop r (checker k ds ps) k ds ps g.

Section Success.
Context {ds:environment} {ps:list name} {g:Syntax.context}
  {tr:list VDecl} {E:VEnv} {d:nat} (formed:chunks ds)
  (state:certified ds tr E) (hit:entries ds Direct)
  (plain:core_structure ds owner = false).
Context (alone:only ds) (local:slots g d) {e:expr} {X:VExpr} (rd:read ps d e = Some X).

Lemma extract r k y : machine ds ps g r k e = Accept y ->
  settled y /\ checked ds ps y /\ exists b, plan ds ps g e y b.
Proof.
  exact (@loop ds ps g tr E d formed state k
    (@cores ds ps g tr E d formed state hit plain alone local k) r e X y rd).
Qed.

Theorem rectangle r k y : machine ds ps g r k e = Accept y ->
  exists b, plan ds ps g e y b /\ turns b <= r /\ need b <= k /\
  forall s j, machine ds ps g s j e =
    if (turns b <=? s) && (need b <=? j) then Accept y else Decline OutOfFuel.
Proof.
  intro run. destruct (extract run) as (_ & _ & b & p).
  pose proof (exact_cost (no_nat formed) hit p) as eq.
  exists b. split;[exact p|]. unfold machine in run. rewrite eq in run.
  destruct (Nat.leb_spec (turns b) r),(Nat.leb_spec (need b) k);try discriminate.
  exact (conj H (conj H0 eq)).
Qed.

Theorem unique y z a b : plan ds ps g e y a -> plan ds ps g e z b ->
  y = z /\ turns a = turns b /\ need a = need b.
Proof.
  intros x w. pose proof (exact_cost (no_nat formed) hit x) as u.
  pose proof (exact_cost (no_nat formed) hit w) as v.
  pose proof (u (turns a) (need a)) as p. pose proof (v (turns b) (need b)) as q.
  rewrite v,!Nat.leb_refl in p. rewrite u,!Nat.leb_refl in q.
  destruct (Nat.leb_spec (turns b) (turns a)),(Nat.leb_spec (need b) (need a));try discriminate.
  destruct (Nat.leb_spec (turns a) (turns b)),(Nat.leb_spec (need a) (need b));try discriminate.
  split;[now injection p|split;lia].
Qed.

Theorem iff_public f y :
  whnf f ds ps g e = Accept y <->
  exists b, plan ds ps g e y b /\ turns b <= limit /\ S (need b) <= f.
Proof.
  split.
  - destruct f as [|k];[discriminate|]. unfold whnf. rewrite (read_supported rd ds).
    intro run. destruct (@rectangle limit k y run) as (b & p & a & c & _).
    exists b. exact (conj p (conj a (le_n_S _ _ c))).
  - intros (b & p & a & c).
    rewrite (public formed hit p rd),(proj2 (Nat.leb_le _ _) a),(proj2 (Nat.leb_le _ _) c).
    reflexivity.
Qed.

Theorem reflect_public f y : whnf f ds ps g e = Accept y ->
  exists min Y, 0 < min <= f /\
  (forall j, whnf j ds ps g e = timed min j y) /\
  read ps d y = Some Y /\
  (forall G, VWHNF E (length ps) vpat_empty G Y /\
    forall T, VCtxWF E (length ps) G -> VHasType E (length ps) G X T ->
      VIsDefEq E (length ps) G X Y T).
Proof.
  intro run. destruct (proj1 (iff_public f y) run) as (b & path & cap & valid).
  destruct (@typed ds ps g tr E d formed state hit e y b path X rd) as [Y [r eq]].
  exists (S (need b)),Y. split;[lia|]. split.
  - intro j. rewrite (public formed hit path rd),(proj2 (Nat.leb_le _ _) cap). reflexivity.
  - split;[exact r|]. intro G. split;[|exact (eq G)].
    destruct f as [|k];[lia|]. unfold whnf in run. rewrite (read_supported rd ds) in run.
    pose proof (proj1 (@extract limit k y run)) as nf.
    exact (proj2 (@read_normal_iff ps d E (length ps) G y Y r) (settled_raw nf)).
Qed.
End Success.

Print Assumptions extract.
Print Assumptions rectangle.
Print Assumptions unique.
Print Assumptions iff_public.
Print Assumptions reflect_public.
