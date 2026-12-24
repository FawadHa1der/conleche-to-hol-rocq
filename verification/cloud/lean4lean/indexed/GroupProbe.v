(** A bounded suffix permits a whole family of prefix tests. The
    right spine of the hidden argument controls the range of validity. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Declarations.
From Joint Require Import PrefixMatchAlias ShapeBase ShapeHistoryWords ShapeAudit ShapePad
  ShapePadBound ShapeSubmit ShapeMixAdmit.
From Joint Require ShapeMixed ShapeTarget ShapeCross ShapeAuditPath PairUpper.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma left p w :
  cmp p w leaf true = 2 + right_depth (inside p w).
Proof.
  unfold cmp. assert (ne : inside p w <> leaf)
    by (unfold inside;destruct w as [|[] w];[destruct p| |];discriminate).
  destruct (inside p w);[contradiction|].
  cbn [ShapeCross.fee right_depth]. lia.
Qed.

Lemma crossed p w v :
  cmp p (false::w) (inside p (true::v)) true = 3 + right_depth (inside p w).
Proof.
  change (S (if ShapeCross.same (inside p w) leaf true true
      then Nat.max (cmp p w leaf true) (ShapeCross.fee leaf (inside p v) 0 true true)
      else cmp p w leaf true) = 3 + right_depth (inside p w)).
  destruct (ShapeCross.same (inside p w) leaf true true) eqn:e.
  - apply ShapeCross.agreement in e as [bad _].
    unfold inside in bad. destruct w as [|[] w];[destruct p| |];discriminate.
  - now rewrite left.
Qed.

Lemma other p w v : cmp p (true::w) (inside p (false::v)) true = 4.
Proof. destruct v as [|[] v];[destruct p| |];reflexivity. Qed.

Lemma through p w v b n : 8 <= n ->
  (S n < cmp p (b::w) (inside p (b::v)) true <-> n < cmp p w (inside p v) true).
Proof.
  intros le. destruct b.
  - change (S n < S (Nat.max 8 (cmp p w (inside p v) true)) <-> n < cmp p w (inside p v) true).
    lia.
  - change (S n < S (if ShapeCross.same (inside p w) (inside p v) true true
                       then Nat.max (cmp p w (inside p v) true) 8
                       else cmp p w (inside p v) true) <-> n < cmp p w (inside p v) true).
    destruct (ShapeCross.same _ _ _ _);lia.
Qed.

Lemma prefix p r z w v :
  r <= 4 -> length w = length z+r+1 ->
  (length z+8 < cmp p w (inside p (z++true::v)) true <->
    exists xs, w = z++true::xs).
Proof.
  intro lim. revert w. induction z as [|b z ih];intros [|a w] len;
    cbn [length] in len;try lia.
  - cbn [length app]. destruct a.
    + change (8 < S (Nat.max 8 (cmp p w (inside p v) true)) <-> exists xs, true::w = true::xs).
      split;[intros;eauto|lia].
    + rewrite crossed. pose proof (short p w).
      split;[lia|intros [xs bad];discriminate].
  - cbn [length app Nat.add]. destruct (Bool.bool_dec a b) as [->|ne].
    + rewrite through by lia. rewrite ih by lia.
      split;intros [xs eq];exists xs;congruence.
    + split;[|intros [xs eq];congruence].
      pose proof (short p w). destruct a,b;try congruence;
        [rewrite other|rewrite crossed];lia.
Qed.

Lemma outside p w v k :
  (k+10 < ShapeCross.fee (hide p w) (hide p v) 0 true true <->
   k+8 < cmp p w (inside p v) true).
Proof.
  change (k+10 < S (Nat.max 8 (S (if ShapeCross.same (inside p w) (inside p v) true true
                                   then Nat.max (cmp p w (inside p v) true) 8
                                   else cmp p w (inside p v) true))) <->
          k+8 < cmp p w (inside p v) true).
  destruct (ShapeCross.same _ _ _ _);lia.
Qed.

Lemma cutoff p k w v :
  length w+p <= k+29 ->
  (reply_at p w opaque (hide p v) true (k+11) = Decline OutOfFuel <->
    k+8 < cmp p w (inside p v) true).
Proof.
  intros size. rewrite <-outside. unfold reply_at.
  rewrite ShapeMixAdmit.admission by discriminate.
  assert (stop : (budget opaque (hide p w) (hide p v) 0 true true true <=? k+11) = false <->
      k+10 < ShapeCross.fee (hide p w) (hide p v) 0 true true).
  { unfold budget,ShapeMixed.fee,ShapeTarget.charge,hide.
    cbn [Bool.eqb barrier]. rewrite Nat.leb_gt,inference_fee,length_app,repeat_length.
    rewrite (proj2 (proj2 (proj2 (parameters (w++repeat false p))))). lia. }
  rewrite <-stop. destruct (budget _ _ _ _ _ _ _ <=? _);[|tauto].
  destruct (ShapeMixed.matches _ _ _ _ _);split;discriminate.
Qed.

Theorem probe p k r z w : r <= 4 -> p+r <= 28 -> length z=k -> length w=k+r+1 ->
  (reply_at p w opaque (hide p (z++repeat true (S r))) true (k+11) = Decline OutOfFuel
    <-> exists xs, w=z++true::xs).
Proof.
  intros lim pad <- size. rewrite cutoff by lia.
  exact (@prefix p r z w (repeat true r) lim size).
Qed.

(** Five remaining bits already suffice to fool this test. *)
Theorem five p : p <= 23 ->
  let w := false :: repeat true 5 in
  reply_at p w opaque (hide p (repeat true 6)) true 11 = Decline OutOfFuel /\
    ~ exists xs, w = true::xs.
Proof.
  intros pad w. split;[|intros [xs eq];discriminate].
  apply (proj2 (@cutoff p 0 w (repeat true 6) ltac:(unfold w;cbn [length repeat];lia))).
  unfold w. cbn [repeat]. rewrite crossed.
  destruct p;change (8 < 9);lia.
Qed.

Print Assumptions left.
Print Assumptions crossed.
Print Assumptions other.
Print Assumptions through.
Print Assumptions prefix.
Print Assumptions outside.
Print Assumptions cutoff.
Print Assumptions probe.
Print Assumptions five.
