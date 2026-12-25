(** With two or fewer inputs per row, seven references above
    the ordinary threshold are insufficient. The four-price
    optimum therefore forces a genuinely ternary row. *)
From Stdlib Require Import List Bool Arith Lia NArith.
From LeanPort Require Import WhnfPolicy EagerPolicy.
From Joint Require Import ComposeData.
From Count Require Limits.
From Live Require Boundaries.
From Slots Require Import Implement.
From Forty Require Import Slice.
From Forty Require Gap JointPrice.
From Zeta Require Import Enumerate JointTest.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition ceiling a i :=
  match i with
  | 0=>a | 1=>a+1 | 2=>2*a+1 | 3=>2*a+3 | 4=>4*a+3
  | 5=>4*a+7 | 6=>8*a+7 | _=>8*a+15
  end.

Lemma base a i : a<=ceiling a i.
Proof. destruct i as [|[|[|[|[|[|[|i]]]]]]];cbn [ceiling];lia. Qed.

Lemma step a i k : 1<=a -> i<=7 -> k<=i -> k<=2 ->
  S (k*ceiling a (i-k))<=ceiling a i.
Proof.
  intros pos small fit few.
  destruct k as [|[|[|k]]];[| | |lia];
    destruct i as [|[|[|[|[|[|[|[|i]]]]]]]];try lia;
    cbn [Nat.sub ceiling];lia.
Qed.

Theorem growth k gs a b : k<=2 -> wide k gs -> 1<=a -> a<=b ->
  forall i,i<=7 -> bill gs b<=bill gs a+i ->
  forall d,In d (scores gs) -> d<=b -> d<=ceiling a i.
Proof.
  intros few rows pos le. induction rows as [|w gs width _ ih];[intros i small room d;contradiction|].
  cbn [bill scores]. intros i small room d hit cap.
  assert (older:bill gs b<=bill gs a+i).
  { destruct (Nat.leb_spec (S (pay (scores gs) w)) b),
             (Nat.leb_spec (S (pay (scores gs) w)) a);lia. }
  apply in_app_iff in hit as [mem|[eq|[]]];[exact (ih i small older d mem cap)|].
  subst d. destruct (le_dec (S (pay (scores gs) w)) a) as [low|high].
  - exact (Nat.le_trans _ _ _ low (base a i)).
  - rewrite (proj2 (Nat.leb_le _ _) cap),(proj2 (Nat.leb_gt (S (pay (scores gs) w)) a) ltac:(lia)) in room.
    pose proof (@Slice.mono gs a b le).
    assert (left:bill gs b<=bill gs a+(i-length w)) by lia.
    pose proof (@Gap.charge (scores gs) w b (ceiling a (i-length w))
      (ih (i-length w) ltac:(lia) left) ltac:(lia)) as price.
    eapply Nat.le_trans;[apply le_n_S;exact price|apply step;lia].
Qed.

Lemma gap k gs a b : k<=2 -> wide k gs -> 1<=a -> 8*a+15<b ->
  In b (scores gs) -> bill gs a+8<=bill gs b.
Proof.
  intros few rows pos big hit. destruct (le_dec (bill gs b) (bill gs a+7)) as [le|n];[|lia].
  pose proof (@growth _ gs a b few rows pos ltac:(lia) 7 ltac:(lia) le b hit (Nat.le_refl _)) as small.
  cbn [ceiling] in small. lia.
Qed.

Lemma bands k gs a b : k<=2 -> valid gs -> wide k gs ->
  N.of_nat a=100000%N -> N.of_nat b=1000000%N ->
  incl [b;Nat.pred b;a;Nat.pred a] (scores gs) -> 41<=expense gs.
Proof.
  intros few ok rows small big all.
  assert (ha:In a (scores gs)) by (apply all;cbn [In];auto).
  assert (hb:In b (scores gs)) by (apply all;now left).
  assert (pa:In (Nat.pred a) (scores gs)) by (apply all;cbn [In];auto).
  assert (pb:In (Nat.pred b) (scores gs)) by (apply all;cbn [In];auto).
  pose proof (@JointPrice.first gs (Nat.pred a) ok pa ltac:(lia)).
  pose proof (@Slice.strict gs (Nat.pred a) a ltac:(lia) ltac:(lia) ha).
  pose proof (@gap k gs a (Nat.pred b) few rows ltac:(lia) ltac:(lia) pb).
  pose proof (@Slice.strict gs (Nat.pred b) b ltac:(lia) ltac:(lia) hb).
  pose proof (Slice.total gs b). lia.
Qed.

Theorem lower k n c : k<=2 -> capped k n c targets -> 41<=c.
Proof.
  intros few (gs & ok & cost & [_ rows] & sites).
  apply (@scores_iff _ _ ok) in sites.
  exact (Nat.le_trans _ _ _ (@bands _ _ _ _ few ok rows Limits.normal_cost Limits.eager_cost sites) cost).
Qed.

Theorem typed k : (exists n,capped k n 40 targets) <-> 3<=k.
Proof.
  split.
  - intros [n yes]. destruct (le_dec k 2) as [few|many];[|lia].
    pose proof (@lower k n 40 few yes). lia.
  - intro enough. exists 19. now apply ternary.
Qed.

Theorem public k : (exists n,restricted k n 40 targets) <-> 3<=k.
Proof.
  rewrite <-typed. split;intros [n yes];exists n.
  - rewrite typed_run. apply (proj1 (@public_run _ _ _ _ Boundaries.positive)). exact yes.
  - rewrite (@public_run _ _ _ _ Boundaries.positive). now apply typed_run.
Qed.

Theorem twenty k n c : 19<=n -> 40<=c -> 3<=k -> capped k n c targets.
Proof.
  intros enough room few.
  destruct (@ternary k few) as (gs & good & cost & [limit width] & answers).
  exists gs. split;[assumption|]. split;[lia|]. split;[split;[lia|assumption]|assumption].
Qed.

Print Assumptions base.
Print Assumptions step.
Print Assumptions growth.
Print Assumptions gap.
Print Assumptions bands.
Print Assumptions lower.
Print Assumptions typed.
Print Assumptions public.
Print Assumptions twenty.
