(** Contextual equivalence has a finite test. Even when a dormant
    tail begins far past the output depth a bound from both input
    depths suffices. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel.
From Joint Require Import StratClosed LimitDecl MultiDecl FlexDecl SharedDecl SharedSearch
  SharedLevel SharedSpectrum SharedTail SharedContext SharedSharp.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma saturated J rs k b : boundary J rs <= k -> k <= b ->
  (crosses J rs b <-> crosses J rs k).
Proof.
  intros lo hi.
  assert (depths : limit rs <= k) by (unfold boundary in lo; lia).
  split.
  - intro t. destruct (from_above (Nat.le_trans _ _ _ lo hi) t)
      as [n [v [xs [m h]]]].
    exists n,v,(map (raise (k-boundary J rs)) xs). split; [exact m|].
    replace k with (boundary J rs + (k-boundary J rs)) at 1 by lia.
    apply leap_raise; [unfold boundary;pose proof (limited m); lia|exact h].
  - intros [n [v [xs [m h]]]].
    exists n,v,(map (raise (b-k)) xs). split; [exact m|].
    replace b with (k+(b-k)) at 1 by lia.
    apply leap_raise; [pose proof (limited m); lia|exact h].
Qed.

Definition compareb J K rs ss :=
  Bool.eqb (escapeb J K rs) (escapeb J K ss) &&
  forallb (fun b => Bool.eqb (crossb J K rs b) (crossb J K ss b))
    (seq 0 (S (Nat.max (boundary J rs) (boundary J ss)))).

Lemma bit x y : Bool.eqb x y = true <-> (x = true <-> y = true).
Proof. destruct x,y; cbn; intuition discriminate. Qed.

Theorem compare_exact J K rs ss : valid J K rs -> valid J K ss ->
  (contextual J K rs ss <-> compareb J K rs ss = true).
Proof.
  intros r s. unfold compareb. rewrite (context_exact r s),andb_true_iff,bit,
    (escape_spec r),(escape_spec s),forallb_forall.
  set (k := Nat.max (boundary J rs) (boundary J ss)).
  split.
  - intros [h g]. split; [exact g|]. intros b _.
    rewrite bit,(cross_spec r),(cross_spec s). apply h.
  - intros [g h]. split; [|exact g].
    assert (same : forall b, b <= k -> (crosses J rs b <-> crosses J ss b)).
    { intros b le. specialize (h b ltac:(apply in_seq;lia)).
      now rewrite bit,(cross_spec r),(cross_spec s) in h. }
    intro b. destruct (le_dec b k); [now apply same|].
    rewrite (@saturated J rs k b (Nat.le_max_l _ _) ltac:(lia)),
      (@saturated J ss k b (Nat.le_max_r _ _) ltac:(lia)). now apply same.
Qed.

Example ladder_four :
  (crossb (index 4) unary (ladder 4) 4,
   allb (index 4) unary (ladder 4),
   totalb (index 4) unary (ladder 4),
   totalb (index 4) unary (List.tl (ladder 4))) = (true,true,true,false).
Proof. reflexivity. Qed.

(** Equal spectra without additions. Crossing 8 after a common seed
    separates them even though the maximum output depth is one. *)
Definition dormant := [(runName,VLSucc a)] : list entry.
Definition gate h : ranks := fun _ => VLMax a (strat_numeral h).

Example delayed_test :
  SharedSpectrum.passes (gate 8) unary dormant a = false /\
  reaches (gate 8) unary dormant 1 = false /\
  crossb (gate 8) unary dormant 7 = false /\
  crossb (gate 8) unary dormant 8 = true /\
  compareb (gate 8) unary dormant [] = false.
Proof. repeat split. Qed.

Print Assumptions saturated.
Print Assumptions bit.
Print Assumptions compare_exact.
Print Assumptions ladder_four.
Print Assumptions delayed_test.
