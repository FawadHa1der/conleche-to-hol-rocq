(** A successful path of checked equalities always composes with
    one extra unit at the original bottom leaves. No external typing
    premise is needed, because every checked edge exposes inference. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy.
From Joint Require Import Arrows ArrowReader DLeafSimple BottomWorld BottomLevel BottomView.
From Joint Require DLeafDecide CrossBase AtomView ShapeBase.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require BottomRawInfer BottomCompare.
From Joint Require Import BottomRaw.
From Joint Require Import BottomRawBound.
From Joint Require BottomRawChain BottomRawSharp AtomCost BottomCost BottomInfer.

Section Environment.
Variable env : environment.
Variable G : list Arrows.tree.
Definition check t u f := check_defeq f env [] (ctx G) (body t) (body u).
Definition reads t f a := infer f env [] (ctx G) (body t)=Accept (paint a).

Lemma principal t f A : infer f env [] (ctx G) (body t)=Accept A ->
  exists a, A=paint a /\ typed (compatible bit) G t a /\ reads t (S f) a.
Proof.
  pose proof (BottomCost.source G t) as source.
  rewrite BottomInfer.public. unfold reads. rewrite BottomInfer.public.
  destruct (BottomCost.analyze G t) as [m [a|e]];cbn [AtomCost.meaning fst snd] in *;
    destruct (Nat.leb_spec (S m) f);try discriminate.
  intro ok. injection ok as <-. exists a. split;[reflexivity|]. split.
  - destruct (@DLeafDecide.witness bit G t _ (eq_sym source)) as [b [ty eq]].
    eapply changeT;[exact ty|exact eq].
  - now rewrite (proj2 (Nat.leb_le (S m) (S f)) ltac:(lia)).
Qed.

Lemma improve t f a : reads t f a -> typed (compatible bit) G t a /\ reads t (S f) a.
Proof.
  intro read. destruct (@principal t f (paint a) read) as [b [same [ok more]]].
  split.
  - eapply changeT;[exact ok|]. unfold compatible. apply BottomCompare.agrees.
    unfold BottomCompare.same. rewrite same.
    exact (proj2 (BottomCompare.agrees b b) eq_refl).
  - unfold reads. now rewrite same.
Qed.

Lemma convert a b f :
  defeq f env [] (ctx G) (paint a) (paint b) =
    if BottomCompare.bill a b <=? f then Accept (BottomCompare.same a b) else Decline OutOfFuel.
Proof.
  rewrite <-(@BottomRaw.conversion env a b f (ctx G)).
  destruct f;[reflexivity|]. unfold defeq. now rewrite !BottomView.supported.
Qed.

Lemma initial t u f : check t u f=Accept tt -> exists a, reads t f a.
Proof.
  unfold check,check_defeq.
  destruct (infer f env [] (ctx G) (body t)) as [A| |] eqn:h;try discriminate.
  destruct (@principal t f A h) as [a [-> _]]. intro. now exists a.
Qed.

Lemma advance t u f a : reads t f a -> check t u f=Accept tt ->
  reads u f a /\ self a<=f /\ BottomRawChain.via a f (body t) (body u).
Proof.
  intro read. unfold check,check_defeq. rewrite read.
  destruct (infer f env [] (ctx G) (body u)) as [A| |] eqn:h;try discriminate.
  destruct (@principal u f A h) as [b [-> [right _]]].
  cbn [Syntax.bind].
  intro run.
  assert (same : paint b=paint a).
  { pose proof run as test. rewrite convert in test.
    destruct (BottomCompare.bill a b <=? f);[|discriminate].
    destruct (BottomCompare.same a b) eqn:eq;[|discriminate].
    apply BottomCompare.agrees in eq. symmetry. now apply BottomView.paints. }
  rewrite same in h,run. split;[exact h|].
  rewrite convert in run. destruct (Nat.leb_spec (BottomCompare.bill a a) f);[|discriminate].
  split;[assumption|]. rewrite (proj2 (BottomCompare.agrees a a) eq_refl) in run.
  cbn [Syntax.bind require] in run.
  rewrite (@BottomRaw.public env G t u a f (proj1 (improve read)) (proj1 (@improve u f a h))) in run.
  apply BottomRawChain.enter. destruct (Nat.leb_spec (price t u a) f);[assumption|discriminate].
Qed.

Lemma last t u f a : reads t f a -> reads u f a -> self a<=f -> price t u a<=f ->
  check t u f=Accept tt.
Proof.
  intros left right type term. unfold check,check_defeq.
  rewrite left,right. cbn [Syntax.bind]. rewrite convert.
  unfold self in type. rewrite (proj2 (Nat.leb_le _ _) type),(proj2 (BottomCompare.agrees a a) eq_refl).
  cbn [Syntax.bind require].
  rewrite (@BottomRaw.public env G t u a f (proj1 (improve left)) (proj1 (improve right))).
  now rewrite (proj2 (Nat.leb_le _ _) term).
Qed.

Fixpoint walk f t (middle:list (tm Arrows.tree)) u :=
  match middle with
  | [] => check t u f=Accept tt
  | v::rest => check t v f=Accept tt /\ walk f v rest u
  end.

Theorem path t middle u f : walk f t middle u -> check t u (S f)=Accept tt.
Proof.
  intro h.
  assert (start : exists a, reads t f a).
  { destruct middle;[eapply initial;exact h|eapply initial;exact (proj1 h)]. }
  destruct start as [a first].
  assert (out : reads u f a /\ self a<=f /\ BottomRawChain.via a f (body t) (body u)).
  { revert t h first. induction middle as [|v rest ih];intros t h first.
    - exact (advance first h).
    - destruct h as [l r]. destruct (advance first l) as [next [le one]].
      destruct (ih v r next) as [final [_ further]].
      exact (conj final (conj le (BottomRawChain.transitive one further))). }
  destruct out as [finish [cost route]].
  eapply last;[apply (proj2 (improve first))|apply (proj2 (improve finish))|lia|].
  apply BottomRawChain.leave,route.
Qed.

End Environment.

Print Assumptions principal.
Print Assumptions improve.
Print Assumptions advance.
Print Assumptions last.
Print Assumptions path.
