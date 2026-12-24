(** Coverage of disjoint tags, with replacement and two spare rows. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel.
From Joint Require Import SharedLevel HiddenModel HiddenCount.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.

From Joint Require WinnerCount.

Section Counts.
Variable (d:nat) (R:nat -> list nat -> Prop).
Definition covers qs := forall i,i<d -> exists x, In x qs /\ R i x.
Definition apart := forall i j x,i<d -> j<d -> R i x -> R j x -> i=j.
Definition spare x := forall i,i<d -> R i x -> False.

Lemma tight qs x : apart -> covers qs -> length qs<=d -> In x qs ->
  (forall i,i<d -> R i x -> exists y, In y qs /\ y<>x /\ R i y) -> False.
Proof.
  intros dis hit small mem replace. destruct (in_split _ _ mem) as [l [r path]].
  assert (keep:forall z, In z qs -> z<>x -> In z (l++r)).
  { intros z m ne. rewrite path,in_app_iff in m. rewrite in_app_iff.
    destruct m as [m|[e|m]];[auto|congruence|auto]. }
  assert (enough:length (seq 0 d)<=length (l++r)).
  { apply (@WinnerCount.pack _ _ R (seq 0 d) (seq_NoDup _ _)).
    - intros i j z a b. apply in_seq in a,b. apply dis;lia.
    - intros i m. apply in_seq in m. destruct (hit i ltac:(lia)) as [z [mz rz]].
      destruct (list_eq_dec Nat.eq_dec z x) as [->|ne].
      + destruct (replace i ltac:(lia) rz) as (y & my & diff & ry).
        exists y. split;[now apply keep|assumption].
      + exists z. split;[now apply keep|assumption]. }
  rewrite path,length_app in small. cbn [length] in small. rewrite length_seq,length_app in enough. lia.
Qed.

Lemma two qs x y : apart -> covers qs -> In x qs -> In y qs -> x<>y ->
  spare x -> spare y -> d+2<=length qs.
Proof.
  intros dis hit mx my ne sx sy. destruct (in_split _ _ mx) as [l [r path]].
  assert (keep:forall z, In z qs -> z<>x -> In z (l++r)).
  { intros z m diff. rewrite path,in_app_iff in m. rewrite in_app_iff.
    destruct m as [m|[e|m]];[auto|congruence|auto]. }
  destruct (le_dec (d+2) (length qs));[assumption|exfalso].
  apply (@tight (l++r) y dis).
  - intros i lt. destruct (hit i lt) as (z & m & ok).
    exists z. split;[apply keep;[assumption|intro e;subst;now apply (sx i lt)]|assumption].
  - rewrite path,length_app in n. cbn [length] in n. rewrite length_app. lia.
  - apply keep;auto.
  - intros i lt ok. exfalso. now apply (sy i lt).
Qed.
End Counts.

Print Assumptions tight.
Print Assumptions two.
