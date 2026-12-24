(** A switch between negative inputs. A reference path must pay for all
    keys. If it avoids the extra region, follow an alternate input whose
    shared prefix already accounts for every full key. The alternate
    must then pay for the extra region and all nonfull keys. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import SemanticModel.
From Joint Require Import HiddenModel HiddenCount GuardBudget.
From Joint Require WinnerCount.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.

(** A first disagreement still shares the question at that position. *)
Definition shared (r v:VLevel) (qs ys:list (list nat)) :=
  qs=ys \/ exists k, incl (firstn k qs) ys /\
    exists xs, In xs (firstn k qs) /\ val xs v<>val xs r.

Lemma head r v xs qs ys : val xs v<>val xs r ->
  shared r v (xs::qs) (xs::ys).
Proof.
  intro different. right. exists 1. split.
  - intros z [<-|[]]. now left.
  - exists xs. now split;[left|].
Qed.

Lemma prefix r v xs qs ys : shared r v qs ys ->
  shared r v (xs::qs) (xs::ys).
Proof.
  intros [->|(k & inc & z & mem & diff)];[now left|].
  right. exists (S k). split.
  - intros u [<-|m];[now left|right;auto].
  - exists z. now split;[right|].
Qed.

Lemma trace n (a:machine n) r v :
  shared r v (transcript a r) (transcript a v).
Proof.
  induction a as [b|n xs next ih];[now left|]. cbn [transcript].
  destruct (Nat.eq_dec (val xs v) (val xs r)) as [->|ne].
  - apply prefix,ih.
  - now apply head.
Qed.

Lemma path n (a:machine n) r v :
  (forall xs, 0<val xs r <-> 0<val xs v) ->
  shared r v (probes a r) (probes a v).
Proof.
  intro live. induction a as [b|n xs next ih];[now left|]. cbn [probes].
  specialize (live xs).
  destruct (Nat.eqb_spec (val xs r) 0) as [e|nz], (Nat.eqb_spec (val xs v) 0) as [e0|nz0];try lia.
  - rewrite e,e0. apply trace.
  - destruct n;[now left|].
    destruct (Nat.eq_dec (val xs v) (val xs r)) as [->|ne].
    + apply prefix,ih.
    + now apply head.
Qed.

(** A finite list needs no decidability of the witness relation.
    Choose one witness per key and retain one with longest prefix. *)
Lemma longest {X:Type} (R:X->nat->Prop) (xs:list X) :
  xs<>[] -> (forall x, In x xs -> exists i, R x i) ->
  exists y j, In y xs /\ R y j /\
    forall x, In x xs -> exists i, i<=j /\ R x i.
Proof.
  induction xs as [|x xs ih];[contradiction|]. intros _ cover.
  destruct (cover x (or_introl eq_refl)) as [i ok].
  destruct xs as [|z xs].
  - exists x,i. split;[now left|]. split;[assumption|].
    intros y [<-|[]]. exists i. auto.
  - destruct (ih ltac:(discriminate) (fun y m=>cover y (or_intror m)))
      as (y & j & mem & best & all).
    destruct (Nat.le_ge_cases i j) as [le|le].
    + exists y,j. split;[now right|]. split;[assumption|].
      intros a [<-|m];[now exists i|auto].
    + exists x,i. split;[now left|]. split;[assumption|].
      intros a [<-|m];[exists i;auto|].
      destruct (all a m) as [k [bound good]]. exists k. split;[lia|assumption].
Qed.

Lemma monotone {A:Type} i j (xs:list A) : i<=j -> incl (firstn i xs) (firstn j xs).
Proof.
  revert j xs. induction i as [|i ih];[intros j xs _ z []|].
  intros [|j] [|x xs] le z;try lia;[intros []|].
  intros [<-|m];[now left|right]. exact (ih j xs ltac:(lia) z m).
Qed.

Section Switch.
Variables (X:Type) (keys:list X) (full:X->bool).
Variables (n:nat) (a:machine n) (r:VLevel) (s:X->VLevel).
Variables (sees:X->list nat->Prop) (cheap:list nat->Prop).

Hypothesis nd : NoDup keys.
Hypothesis disjoint : forall i j xs, In i keys -> In j keys ->
  sees i xs -> sees j xs -> i=j.
Hypothesis spare : forall i xs, In i keys -> sees i xs -> ~cheap xs.

Lemma packed qs :
  (forall i, In i keys -> exists xs, In xs qs /\ sees i xs) ->
  (exists xs, In xs qs /\ cheap xs) -> S (length keys) <= length qs.
Proof.
  intros cover (xs & mem & low). apply in_split in mem as [l [t ->]].
  assert (bound:length keys<=length (l++t)).
  { apply (@WinnerCount.pack _ _ sees keys nd disjoint).
    intros i hi. destruct (cover i hi) as (ys & found & seen).
    exists ys. split;[|assumption]. apply in_app_iff.
    apply in_app_iff in found as [left|[<-|right]];auto.
    exfalso. exact (spare hi seen low). }
  rewrite length_app in *. cbn [length]. lia.
Qed.

Theorem lower :
  (exists f, In f keys /\ full f=true) ->
  (forall i, In i keys -> exists xs, In xs (probes a r) /\ sees i xs) ->
  (forall f, In f keys -> full f=true ->
    (exists xs, In xs (probes a (s f)) /\ cheap xs) /\
    (forall i, In i keys -> full i=false ->
      exists xs, In xs (probes a (s f)) /\ sees i xs)) ->
  (forall f, In f keys -> full f=true -> forall xs,
    val xs (s f)<>val xs r -> cheap xs \/ sees f xs) ->
  (forall f, In f keys -> full f=true -> forall xs,
    0<val xs r <-> 0<val xs (s f)) ->
  length keys + 2 <= n.
Proof.
  intros (f0 & m0 & h0) reference alt different positive.
  apply Nat.nlt_ge. intro small.
  assert (avoid : forall xs, In xs (probes a r) -> ~cheap xs).
  { intros xs mem low. pose proof (packed reference (ex_intro _ xs (conj mem low))) as le.
    rewrite GuardBudget.size in le. lia. }
  set (R:=fun f k => incl (firstn k (probes a r)) (probes a (s f)) /\
    exists xs, In xs (firstn k (probes a r)) /\ sees f xs).
  assert (cover : forall f, In f (filter full keys) -> exists k, R f k).
  { intros f mem. apply filter_In in mem as [m h].
    destruct (path a (positive f m h)) as [eq|(k & inc & xs & seen & diff)].
    - destruct (proj1 (alt f m h)) as (xs & hit & yes).
      exfalso. apply (avoid xs);[now rewrite eq|assumption].
    - exists k. split;[assumption|]. exists xs. split;[assumption|].
      destruct (different f m h xs diff) as [low|ok];[|assumption].
      exfalso. apply (avoid xs);[|assumption].
      rewrite <-(firstn_skipn k (probes a r)). apply in_or_app. now left. }
  assert (live : filter full keys<>[]).
  { assert (mem:In f0 (filter full keys)) by (now apply filter_In).
    intro empty. rewrite empty in mem. contradiction. }
  destruct (longest live cover) as (f & j & mem & [inc _] & all).
  apply filter_In in mem as [m h]. destruct (alt f m h) as [low part].
  assert (bound : S (length keys)<=length (probes a (s f))).
  { apply packed;[|assumption]. intros i inside. destruct (full i) eqn:active;[|auto].
    destruct (all i ltac:(now apply filter_In)) as (k & le & _ & xs & hit & seen).
    exists xs. split;[|assumption]. apply inc. exact (@monotone _ k j _ le xs hit). }
  rewrite GuardBudget.size in bound. lia.
Qed.
End Switch.

Print Assumptions path.
Print Assumptions longest.
Print Assumptions packed.
Print Assumptions lower.
