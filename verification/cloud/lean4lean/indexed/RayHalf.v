(** Separators without successor at a marked coordinate. For the
    all-zero pattern one successor suffices. Doubling every argument
    embeds these observations into the disjoint depth-two tests. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel LevelPeak LevelAxis RayLabels RaySeparate RayOptimal.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition twice (xs:list nat) := map (fun x => 2*x) xs.
Definition signal (k:option nat) :=
  match k with None => VLSucc VLZero | Some i => VLParam i end.

Lemma index xs i : atn (twice xs) i = 2 * atn xs i.
Proof.
  revert xs. induction i;intros [|a xs];try reflexivity. exact (IHi xs).
Qed.

Local Abbreviation val := vlevel_eval.
Lemma scale xs k : val (twice xs) (high k) = 2 * val xs (signal k).
Proof. destruct k as [i|];[apply index|reflexivity]. Qed.

Section Test.
Variable (ys:list nat) (k:option nat).

Fixpoint base n :=
  match n with
  | 0 => VLZero
  | S j => if skip k j then base j else
      VLMax (base j) (if atn ys j =? 0 then VLIMax (signal k) (VLParam j) else VLParam j)
  end.
Fixpoint gate n :=
  match n with
  | 0 => signal k
  | S j => if skip k j || (atn ys j =? 0) then gate j else VLIMax (gate j) (VLParam j)
  end.

Lemma bounds n U d : n <= U -> vlevel_wf U (signal k) -> depth (signal k) <= d ->
  vlevel_wf U (base n) /\ vlevel_wf U (gate n) /\ depth (base n) <= d /\ depth (gate n) <= d.
Proof.
  intros cap ok small. induction n as [|n ih].
  - cbn [base gate depth vlevel_wf]. repeat split;try assumption;lia.
  - destruct (ih ltac:(lia)) as (a & b & c & e).
    cbn [base gate]. destruct (skip k n),(atn ys n =? 0);
      cbn [orb depth vlevel_wf];repeat split;try assumption;lia.
Qed.

Lemma rescale xs n :
  val (twice xs) (floor ys k n) = Nat.max 1 (2*val xs (base n)) /\
  val (twice xs) (gated ys k n) = 2*val xs (gate n).
Proof.
  induction n as [|n [a b]];[split;[reflexivity|apply scale]|].
  cbn [floor base gated gate]. destruct (skip k n);[auto|].
  destruct (atn ys n =? 0);cbn [orb vlevel_eval];rewrite a,b,?scale;
    fold (atn (twice xs) n) (atn xs n);rewrite index;unfold vlevel_imax_nat;
    destruct (atn xs n);cbn [Nat.mul Nat.add];split;lia.
Qed.

Theorem lift U xs :
  (val xs (base U) <> val xs (VLMax (base U) (gate U))) <->
  hit U (ys,k) (twice xs).
Proof.
  unfold hit,other. cbn [fst snd vlevel_eval]. destruct (rescale xs U) as [a b]. lia.
Qed.
End Test.

Print Assumptions index.
Print Assumptions scale.
Print Assumptions bounds.
Print Assumptions rescale.
Print Assumptions lift.
