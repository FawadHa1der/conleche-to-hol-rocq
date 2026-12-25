(** A stopped path consumes at least two units of syntax without
    adding to the number of continuations. Discount both assumption
    rows and immediate uses of such rows when bounding the peak. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import Arrows ComposeData ArrowMachine PickTable NeutralRead NeutralCost NeutralBound.
From Joint Require ComposeOpt.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Definition price ds i := fst (nth i ds zero).
Definition live d := match d:nat with 0=>0 | _=>1 end.
Fixpoint uses ds (w:word) :=
  match w with []=>0 | i::u=>live (price ds i)+uses ds u end.
Fixpoint net (xs:rows) :=
  match xs with
  | []=>0
  | None::ys=>net ys
  | Some v::ys=>S (uses (costs ys) v + net ys)
  end.
Lemma counts ds w : uses ds w<=length w.
Proof. induction w;[reflexivity|]. cbn [uses length]. destruct (price ds a);cbn [live];lia. Qed.

Lemma dominant ds w : exists i,fst (plan ds w)<=uses ds w*price ds i.
Proof.
  induction w as [|j w [i ih]];[exists 0;reflexivity|].
  assert (head:fst (plan ds (j::w))<=price ds j+fst (plan ds w)).
  { cbn [plan]. unfold price. destruct (nth j ds zero) as [d [|k r]],(plan ds w);
      cbn [fst];lia. }
  cbn [uses]. destruct (le_dec (price ds j) (price ds i)) as [le|gt].
  - exists i. destruct (price ds j);cbn [live Nat.mul];lia.
  - exists j. assert (show_le:price ds i<=price ds j) by lia. pose proof (Nat.mul_le_mono_l _ _ (uses ds w) (show_le)).
    destruct (price ds j);cbn [live Nat.mul];lia.
Qed.

Lemma scaled xs : forall n k i, net xs+k<=n -> k*price (costs xs) i<=ComposeOpt.peak n.
Proof.
  induction xs as [|o xs ih];intros n k i room.
  - destruct i;unfold price;cbn [costs nth zero fst];rewrite Nat.mul_0_r;apply Nat.le_0_l.
  - destruct (Nat.lt_ge_cases i (length (costs xs))) as [lt|ge].
    + unfold price. cbn [costs]. rewrite app_nth1 by assumption.
      apply ih. destruct o;cbn [net] in room;lia.
    + unfold price. cbn [costs]. rewrite app_nth2 by assumption.
      destruct (i-length (costs xs)) as [|j].
      * destruct o as [v|];[|rewrite Nat.mul_0_r;apply Nat.le_0_l].
        destruct (dominant (costs xs) v) as [j bound].
        cbn [nth charge]. destruct (plan (costs xs) v) as [d r]. cbn [fst] in *.
        eapply Nat.le_trans with (k*S (ComposeOpt.peak (net xs + uses (costs xs) v))).
        -- apply Nat.mul_le_mono_l,le_n_S.
           exact (Nat.le_trans _ _ _ bound (ih _ _ j (Nat.le_refl _))).
        -- apply ComposeOpt.upper. cbn [net] in room. lia.
      * destruct j;cbn [nth zero fst];rewrite Nat.mul_0_r;apply Nat.le_0_l.
Qed.

Lemma peak xs w n : net xs+uses (costs xs) w<=n -> fst (plan (costs xs) w)<=ComposeOpt.peak n.
Proof.
  intro room. destruct (dominant (costs xs) w) as [i large].
  exact (Nat.le_trans _ _ _ large (@scaled xs n _ i room)).
Qed.

Definition space (ds:list summary) m n :=
  m<=n /\ forall i,snd (nth i ds zero)<>[] -> m+1+live (price ds i)<=n.

Lemma reserve ds m n w : space ds m n -> snd (plan ds w)<>[] ->
  m+uses ds w+2<=n+length w.
Proof.
  intros [base row]. induction w as [|j w ih];[intro bad;now exfalso;apply bad|].
  cbn [plan uses length]. specialize (row j). unfold price in *. destruct (nth j ds zero) as [d [|i r]].
  - destruct (plan ds w) as [e s]. cbn [snd] in *. intro ne. specialize (ih ne).
    destruct d;cbn [fst live];lia.
  - intros _. specialize (row ltac:(discriminate)). pose proof (counts ds w).
    destruct d;cbn [live fst] in *;lia.
Qed.

Lemma discount xs : space (costs xs) (net xs) (ComposeData.size (erase xs)).
Proof.
  induction xs as [|o xs ih].
  - split;[reflexivity|]. intros [|i] bad;exfalso;apply bad;reflexivity.
  - change (space (costs (o::xs)) (net (o::xs))
      (S (length (body_of o) + ComposeData.size (erase xs)))).
    destruct ih as [base row].
    assert (room:net (o::xs)<=S (length (body_of o)+ComposeData.size (erase xs))).
    { destruct o as [w|];cbn [net body_of length];[pose proof (counts (costs xs) w)|];lia. }
    split;[assumption|]. intro i. unfold price. cbn [costs].
    destruct (Nat.lt_ge_cases i (length (costs xs))) as [lt|ge].
    + rewrite app_nth1 by assumption. intro stop. specialize (row i stop). unfold price in row.
      destruct o as [v|];cbn [net body_of length];[pose proof (counts (costs xs) v)|];lia.
    + rewrite app_nth2 by assumption. destruct (i-length (costs xs)) as [|[|j]];try (intro bad;now exfalso;apply bad).
      destruct o as [v|];[|intros _;cbn [body_of net nth charge fst length live];lia].
      cbn [nth body_of net charge].
      pose proof (@reserve (costs xs) _ _ v (conj base row)) as strict.
      destruct (plan (costs xs) v) as [d r]. cbn [fst live snd] in *.
      intro ne. specialize (strict ne). lia.
Qed.

Theorem stopped xs w d r n : plan (costs xs) w=(d,r) -> r<>[] ->
  budget xs w<=n+2 -> d<=ComposeOpt.peak n.
Proof.
  intros path ne room. unfold budget in room.
  pose proof (@reserve _ _ _ w (discount xs)) as strict. rewrite path in strict.
  pose proof (@peak xs w n ltac:(specialize (strict ne);lia)) as bound.
  rewrite path in bound. exact bound.
Qed.

Theorem small ns a env xs w ps g x d r f :
  accept ns a env=Some xs -> below (length xs) w -> program g x ->
  plan (costs xs) w=(d,r) -> r<>[] -> budget xs w<=42 ->
  agree ns env w ps g x f.
Proof.
  intros read vis pg route ne room. apply (@enough ns a env xs w ps g x read vis pg d r f route).
  exact (Nat.le_lt_trans _ _ _ (@stopped xs w d r 40 route ne room) ComposeOpt.forty).
Qed.

Print Assumptions counts.
Print Assumptions dominant.
Print Assumptions scaled.
Print Assumptions peak.
Print Assumptions reserve.
Print Assumptions discount.
Print Assumptions stopped.
Print Assumptions small.
