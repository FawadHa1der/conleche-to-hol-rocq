(** At six bits there is just one false positive for the root
    probe. Test that word separately before reading the suffix. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Declarations.
From Joint Require Import PrefixMatchAlias ShapeBase ShapeHistoryWords ShapeAudit ShapePad
  ShapePadBound.
From Joint Require ShapeTwo PairUpper GroupProbe GroupUpper.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition special := false :: repeat true 5.

Lemma longest p xs : length xs < right_depth (inside p xs) ->
  xs = repeat true (length xs).
Proof.
  induction xs as [|[|] xs ih];[reflexivity| |].
  - change (S (length xs) < S (right_depth (inside p xs)) ->
            true :: xs = true :: repeat true (length xs)).
    intro longer. f_equal. apply ih. lia.
  - intro impossible. change (S (length xs) < 1) in impossible. lia.
Qed.

Lemma first_bit p a xs : p <= 23 -> length xs = 5 -> a::xs <> special ->
  ShapeTwo.flag (reply_at p (a::xs) opaque (hide p (repeat true 6)) true 11) = a.
Proof.
  intros pad len ne.
  pose proof (@GroupProbe.cutoff p 0 (a::xs) (repeat true 6)
    ltac:(cbn [length];lia)) as cutoff.
  destruct a.
  - apply PairUpper.flag_true,cutoff.
    change (8 < S (Nat.max 8 (cmp p xs (inside p (repeat true 5)) true))). lia.
  - apply not_true_is_false. rewrite PairUpper.flag_true,cutoff.
    cbn [repeat]. rewrite GroupProbe.crossed.
    intro high. pose proof (@longest p xs ltac:(lia)) as forced.
    apply ne. unfold special. now rewrite len in forced;rewrite forced.
Qed.

Lemma last_five p n z xs : p <= 23 -> 5 <= n -> length xs=5 ->
  execute p (GroupUpper.read_bits p 5 n z) (z++xs) = z++xs.
Proof.
  intros pad room len. destruct n;[lia|]. destruct xs as [|a xs];[discriminate|].
  cbn [length] in len. injection len as len.
  change (execute p (GroupUpper.read_bits p 4 n
    (z++[ShapeTwo.flag (reply_at p (z++a::xs) opaque (hide p (z++repeat true 5))
       true (length z+11))])) (z++a::xs) = z++a::xs).
  pose proof (@GroupUpper.follow p z a xs ltac:(lia) ltac:(lia)) as bit.
  rewrite len in bit. rewrite bit.
  replace (z++a::xs) with ((z++[a])++xs) by (now rewrite <-app_assoc).
  apply GroupUpper.learned;lia.
Qed.

Lemma singleton p w : length w=6 ->
  (ShapeTwo.accepted (reply_at p w opaque (hide p special) true (18+p)) = true <->
    w = special).
Proof.
  intro len. rewrite <-(@ShapePad.reveals p w special (18+p) ltac:(lia)).
  destruct (reply_at p w opaque (hide p special) true (18+p));cbn [ShapeTwo.accepted].
  - split;[eauto|reflexivity].
  - split;[discriminate|intros [out bad];discriminate].
  - split;[discriminate|intros [out bad];discriminate].
Qed.

Definition seven p : strategy 7 :=
  ask opaque (hide p (repeat true 6)) true 11 (fun first =>
    ask opaque (hide p special) true (18+p) (fun second =>
      if ShapeTwo.accepted second then PairUpper.keep p 5 special
      else GroupUpper.read_bits p 5 5 [ShapeTwo.flag first])).

Theorem solves_seven p : p <= 23 -> solves_at p 6 (seven p).
Proof.
  intros pad [|a xs] len;[discriminate|].
  pose proof (@singleton p (a::xs) len) as exact_test.
  cbn [length] in len. unfold seven. cbn [execute].
  destruct (ShapeTwo.accepted (reply_at p (a::xs) opaque (hide p special) true (18+p)))
    eqn:status.
  - rewrite PairUpper.retained. symmetry. now apply exact_test.
  - assert (ne : a::xs <> special) by (intro eq;apply exact_test in eq;discriminate).
    rewrite (@first_bit p a xs pad ltac:(lia) ne).
    exact (@last_five p 5 [a] xs pad ltac:(lia) ltac:(lia)).
Qed.

Theorem upper p : p <= 23 -> exists t:strategy 7, solves_at p 6 t.
Proof. intro pad. exists (seven p). exact (solves_seven pad). Qed.

Print Assumptions longest.
Print Assumptions first_bit.
Print Assumptions last_five.
Print Assumptions singleton.
Print Assumptions solves_seven.
Print Assumptions upper.
