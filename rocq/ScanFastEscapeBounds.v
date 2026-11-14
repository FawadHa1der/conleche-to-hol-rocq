(** Every successful indexed escape consumes existing bytes and advances.
    Zero-default out-of-bounds lookahead cannot fabricate a hex digit. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Arith.Compare_dec Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes ScanCursor ScanFastHexWord ScanFastHexSlice
  ScanFastEscapeOne ScanFastContinuation.
Import ListNotations ScanTypes.
Open Scope nat_scope.
Unset Implicit Arguments.
Module ScanFastEscapeBounds.

Lemma byte_nonzero b i : ScanCursor.byteAt b i<>0 -> i<length b.
Proof.
  intro H; destruct (lt_dec i (length b)); [assumption|].
  unfold ScanCursor.byteAt in H; rewrite nth_overflow in H by lia; contradiction.
Qed.

Lemma hex4_read_bound b j v : ScanFastHexWord.hex4 b j=Some v -> j+4<=length b.
Proof.
  rewrite ScanFastHexSlice.hex4_suffix.
  destruct (skipn j b) as [|a [|c [|d [|e rest]]]] eqn:E; try discriminate.
  pose proof (f_equal (@length nat) E) as size.
  rewrite length_skipn in size; cbn [length] in size; intro H; lia.
Qed.

Theorem success b j cp next : ScanFastEscapeOne.escape b j=Some(cp,next) ->
  j+2<=next /\ next<=length b.
Proof.
  unfold ScanFastEscapeOne.escape.
  destruct (ScanFastEscapeOne.simple (ScanCursor.byteAt b (j+1))) as [v|] eqn:S.
  - intro H; inversion H; subst cp next.
    assert (inside:j+1<length b).
    { apply byte_nonzero. intro zero; rewrite zero in S; discriminate. }
    split; lia.
  - destruct (negb (ScanCursor.byteAt b (j+1)=?117)); [discriminate|].
    destruct (ScanFastHexWord.hex4 b (j+1+1)) as [v|] eqn:H; [|discriminate].
    pose proof (hex4_read_bound b (j+1+1) v H) as prefix.
    destruct ((v <?55296)||(57344<=?v))%Z.
    + intro E; inversion E; subst cp next; split; lia.
    + destruct (56320<=?v)%Z.
      * intro E; inversion E; subst cp next; split; lia.
      * intro E; injection E as E.
        pose proof (f_equal snd E) as index; cbn [snd] in index.
        pose proof (ScanFastContinuation.next b (j+1+1+1+1+1+1) v) as cases.
        rewrite index in cases; destruct cases as [same|advance].
        -- subst next; split; lia.
        -- assert (bound:j+1+1+1+1+1+1+6<=length b).
           { apply ScanFastContinuation.advanced_bound with (v:=v).
             rewrite index; lia. }
           split; lia.
Qed.
End ScanFastEscapeBounds.
Print Assumptions ScanFastEscapeBounds.success.
