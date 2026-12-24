(** At offset zero both arms of the nested imax rule can be empty,
    yet a strict evaluator visits both. Count calls on this fragment
    and give a single-spine fast path preserving every fuel outcome. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax Universes.
From Joint Require Arrows ShapeBase AtomView BottomLevel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition reading := (nat * result (list sublevel))%type.

(** Count the root, both children of each nested imax rule, and calls
    at zero fuel. A fallback is one opaque call. On BottomLevel.rank
    every non-timeout leaf has right operand zero and needs no recursion. *)
Fixpoint measured f u p : reading :=
  match f with
  | 0 => (1,Decline OutOfFuel)
  | S n =>
    match u with
    | LIMax a (LIMax b c) =>
      let '(i,x):=measured n (LIMax a c) p in
      let '(j,y):=measured n (LIMax b c) p in
      (S (i+j),combine_levels x y)
    | _ => (1,normalize_aux (S n) u p 0)
    end
  end.

Lemma measured_ok f u p : snd (measured f u p)=normalize_aux f u p 0.
Proof.
  revert u. induction f as [|f ih];intro u;[reflexivity|].
  destruct u as [|a|a b|a [|b|b c|b c|b|b]|i|i];try reflexivity.
  cbn [measured normalize_aux]. rewrite <-(ih (LIMax a c)),<-(ih (LIMax b c)).
  destruct (measured f (LIMax a c) p),(measured f (LIMax b c) p). reflexivity.
Qed.

Definition step (r:reading) : reading := (S (fst r),snd r).
Fixpoint scan f (u:level) : option reading :=
  match f with
  | 0 => Some (1,Decline OutOfFuel)
  | S n =>
    match u with
    | LIMax _ LZero => Some (1,Accept [])
    | LIMax _ (LIMax b c) => option_map step (scan n (LIMax b c))
    | _ => None
    end
  end.

Lemma copies f a b c : scan f (LIMax a c)=scan f (LIMax b c).
Proof. destruct f;reflexivity. Qed.

Lemma strict f u p n x : scan f u=Some (n,x) ->
  measured f u p=(2^n-1,x) /\ (x=Accept [] \/ x=Decline OutOfFuel).
Proof.
  revert u n x. induction f as [|f ih];intros u n x hit.
  - injection hit as <- <-. split;[reflexivity|auto].
  - destruct u as [|a|a b|a [|b|b c|b c|b|b]|i|i];try discriminate.
    + injection hit as <- <-. split;[reflexivity|auto].
    + cbn [scan] in hit.
      destruct (scan f (LIMax b c)) as [[m y]|] eqn:e;[|discriminate].
      injection hit as <- <-.
      destruct (ih _ _ _ e) as [right answer].
      pose proof (proj1 (ih (LIMax a c) _ _ (eq_trans (copies f a b c) e))) as left.
      cbn [measured]. rewrite left,right.
      assert (eq : S (2^m-1+(2^m-1))=2^S m-1).
      { pose proof (Nat.pow_nonzero 2 m ltac:(lia)). rewrite Nat.pow_succ_r by lia. lia. }
      rewrite eq. split;[destruct answer as [->| ->];reflexivity|assumption].
Qed.

(** This wrapper leaves the ordinary normalizer in place on all
    unrecognized spines. The preflight meta check is preserved. *)
Definition fast_aux f u p :=
  match scan f u with
  | Some (_,x) => x
  | None => normalize_aux f u p 0
  end.
Definition fast_level f u :=
  if level_has_meta u then Reject MetaVariable else fast_aux f u [].

Theorem fast_aux_ok f u p : fast_aux f u p=normalize_aux f u p 0.
Proof.
  unfold fast_aux. destruct (scan f u) as [[n x]|] eqn:e;[|reflexivity].
  rewrite <-measured_ok,(proj1 (@strict f u p n x e)). reflexivity.
Qed.

Theorem fast_level_ok f u : fast_level f u=normalize_level f u.
Proof. unfold fast_level,normalize_level. now rewrite fast_aux_ok. Qed.

Definition fast_equiv f u v :=
  xs <- fast_level f u ;; ys <- fast_level f v ;;
  Accept (sublevels_le xs ys && sublevels_le ys xs).

Theorem fast_equiv_ok f u v : fast_equiv f u v=level_equiv f u v.
Proof. unfold fast_equiv,level_equiv. now rewrite !fast_level_ok. Qed.

Local Abbreviation R a := (ShapeBase.right_depth (AtomView.shape a)).
Local Abbreviation rank := BottomLevel.rank.

Lemma hit a f :
  scan f (rank a)=Some (S (Nat.min f (R a)),
    if S (R a)<=?f then Accept [] else Decline OutOfFuel).
Proof.
  revert f. induction a as [i|l _ r ih];intros [|f];try reflexivity.
  change (scan (S f) (LIMax (rank l) (rank r))=
    Some (S (S (Nat.min f (R r))),if S (R r)<=?f then Accept [] else Decline OutOfFuel)).
  assert (next : forall x, scan (S f) (LIMax x (rank r))=option_map step (scan f (rank r)))
    by (intro x;destruct r;reflexivity).
  now rewrite next,ih.
Qed.

(** Exact call count even when starved. Stopping one unit below
    the first success still visits the entire binary tree. *)
Theorem cost a f p :
  measured f (rank a) p =
    (2^S (Nat.min f (R a))-1,if S (R a)<=?f then Accept [] else Decline OutOfFuel).
Proof. exact (proj1 (@strict _ _ p _ _ (hit a f))). Qed.

Theorem boundary a p :
  measured (R a) (rank a) p = (2^S (R a)-1,Decline OutOfFuel) /\
  measured (S (R a)) (rank a) p = (2^S (R a)-1,Accept []).
Proof.
  rewrite !cost,Nat.min_id,Nat.min_r by lia.
  rewrite Nat.leb_refl,(proj2 (Nat.leb_gt _ _) (Nat.lt_succ_diag_r _)). auto.
Qed.

(** Check the ordinary result by rewriting first. Computing measured
    or the original strict evaluation here would expand billions of
    calls, although the successful normalized list is empty. *)
Local Definition deep := Nat.iter 32 (Arrows.arr (Arrows.leaf 0)) (Arrows.leaf 0).
Example large :
  level_equiv 32 (rank deep) LZero = Decline OutOfFuel /\
  level_equiv 33 (rank deep) LZero = Accept true.
Proof. rewrite <-!fast_equiv_ok. vm_compute. now split. Qed.

Print Assumptions measured_ok.
Print Assumptions copies.
Print Assumptions strict.
Print Assumptions fast_aux_ok.
Print Assumptions fast_level_ok.
Print Assumptions fast_equiv_ok.
Print Assumptions hit.
Print Assumptions cost.
Print Assumptions boundary.
Print Assumptions large.
