(** An exact fuel profile for the executable universe normalizer.
    Each level stores its own cost and the cost of an imax having
    that level on the right, as a function of the left cost. *)
From Stdlib Require Import List Bool Arith Lia.
From LeanPort Require Import Syntax Universes.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Fixpoint profile (u:level) : nat * (nat -> nat) :=
  match u with
  | LZero | LMVar _ => (1,fun _ => 1)
  | LParam _ => (1,S)
  | LSucc x => (S (fst (profile x)),fun a => S (Nat.max a (fst (profile x))))
  | LMax x y => (S (Nat.max (fst (profile x)) (fst (profile y))),
      fun a => S (Nat.max (snd (profile x) a) (snd (profile y) a)))
  | LIMax x y => (snd (profile y) (fst (profile x)),
      fun a => S (Nat.max (snd (profile y) a) (snd (profile y) (fst (profile x)))))
  end.

Definition cost u := fst (profile u).

Lemma positive u : 0 < cost u.
Proof.
  destruct u as [|u|x y|x y|n|m];try apply Nat.lt_0_succ.
  destruct y;apply Nat.lt_0_succ.
Qed.

(** Compare the result with a later run, at any larger fuel. *)
Definition trace f n (x y:result (list sublevel)) :=
  if n <=? f then exists xs, x = Accept xs /\ y = Accept xs
  else x = Decline OutOfFuel.

Lemma pair f a b x y x' y' :
  trace f a x x' -> trace f b y y' ->
  trace (S f) (S (Nat.max a b)) (combine_levels x y) (combine_levels x' y').
Proof.
  unfold trace. destruct (Nat.leb_spec a f), (Nat.leb_spec b f),
    (Nat.leb_spec (S (Nat.max a b)) (S f));try lia.
  - intros [xs [-> ->]] [ys [-> ->]]. exists (xs ++ ys). auto.
  - intros [xs [-> ->]] ->. reflexivity.
  - intros -> _. reflexivity.
  - intros -> _. reflexivity.
Qed.

Lemma lift f n x y (g:list sublevel -> list sublevel) :
  trace f n x y ->
  trace (S f) (S n) (z <- x ;; Accept (g z)) (z <- y ;; Accept (g z)).
Proof.
  unfold trace. change (S n <=? S f) with (n <=? f).
  destruct (n <=? f).
  - intros [xs [-> ->]]. exists (g xs). auto.
  - intros ->. reflexivity.
Qed.

Theorem profile_aux f g u p k : f <= g -> level_has_meta u = false ->
  trace f (cost u) (normalize_aux f u p k) (normalize_aux g u p k).
Proof.
  revert g u p k. induction f as [|f ih];intros g u p k le ok.
  - unfold trace. destruct (Nat.leb_spec (cost u) 0);[pose proof (positive u);lia|reflexivity].
  - destruct g as [|g];[lia|]. apply le_S_n in le.
    specialize (ih g).
    destruct u as [|u|a b|a b|n|m];cbn [level_has_meta] in ok;try discriminate.
    + unfold trace. eexists. split;reflexivity.
    + exact (ih u p (S k) le ok).
    + apply Bool.orb_false_iff in ok as [l r].
      exact (pair (ih a p k le l) (ih b p k le r)).
    + apply Bool.orb_false_iff in ok as [l r].
      destruct b as [|y|y z|y z|n|m];cbn [level_has_meta] in r;try discriminate.
      * unfold trace. eexists. split;reflexivity.
      * exact (pair (ih a p k le l) (ih y p (S k) le r)).
      * apply Bool.orb_false_iff in r as [r1 r2].
        exact (pair (ih (LIMax a y) p k le (proj2 (Bool.orb_false_iff _ _) (conj l r1)))
          (ih (LIMax a z) p k le (proj2 (Bool.orb_false_iff _ _) (conj l r2)))).
      * assert (rz : level_has_meta (LIMax a z) = false).
        { cbn [level_has_meta]. apply Bool.orb_false_iff in r as [_ hz]. now rewrite l,hz. }
        exact (pair (ih (LIMax a z) p k le rz) (ih (LIMax y z) p k le r)).
      * exact (lift (fun xs => const_atom p k ++ SubVar (guard_insert n p) n k :: xs)
          (ih a (guard_insert n p) k le l)).
    + unfold trace. eexists. split;reflexivity.
Qed.

(** A single list is returned at every sufficient fuel. *)
Theorem threshold u : level_has_meta u = false ->
  exists xs, forall f, normalize_level f u =
    if cost u <=? f then Accept xs else Decline OutOfFuel.
Proof.
  intro ok.
  assert (start : exists xs, normalize_aux (cost u) u [] 0 = Accept xs).
  { pose proof (profile_aux [] 0 (le_n (cost u)) ok) as p.
    unfold trace in p. rewrite Nat.leb_refl in p. destruct p as [xs [h _]]. now exists xs. }
  destruct start as [xs at_cost]. exists xs. intro f. unfold normalize_level. rewrite ok.
  destruct (Nat.leb_spec (cost u) f) as [hi|lo].
  - pose proof (profile_aux [] 0 hi ok) as p.
    unfold trace in p. rewrite Nat.leb_refl,at_cost in p.
    destruct p as [ys [h eq]]. injection h as <-. exact eq.
  - pose proof (profile_aux [] 0 (le_n f) ok) as p.
    unfold trace in p. now rewrite (proj2 (Nat.leb_gt _ _) lo) in p.
Qed.

Theorem normalize_success f u : level_has_meta u = false ->
  cost u <= f -> exists xs, normalize_level f u = Accept xs.
Proof.
  intros ok hi. destruct (threshold ok) as [xs eq].
  exists xs. now rewrite eq,(proj2 (Nat.leb_le _ _) hi).
Qed.

Theorem normalize_iff f u :
  (exists xs, normalize_level f u = Accept xs) <->
  level_has_meta u = false /\ cost u <= f.
Proof.
  split;[|intros [ok hi];exact (normalize_success ok hi)].
  intros [xs eq]. destruct (level_has_meta u) eqn:ok.
  - unfold normalize_level in eq. rewrite ok in eq. discriminate.
  - split;[reflexivity|]. destruct (threshold ok) as [ys response].
    rewrite response in eq. destruct (Nat.leb_spec (cost u) f);[assumption|discriminate].
Qed.

Theorem normalize_stable f g u xs :
  normalize_level f u = Accept xs -> f <= g -> normalize_level g u = Accept xs.
Proof.
  intros eq le.
  destruct (proj1 (normalize_iff f u) (ex_intro _ xs eq)) as [ok hi].
  destruct (threshold ok) as [ys response].
  rewrite response,(proj2 (Nat.leb_le _ _) hi) in eq.
  now rewrite response,(proj2 (Nat.leb_le _ _) (Nat.le_trans _ _ _ hi le)).
Qed.

Print Assumptions positive.
Print Assumptions pair.
Print Assumptions lift.
Print Assumptions profile_aux.
Print Assumptions threshold.
Print Assumptions normalize_success.
Print Assumptions normalize_iff.
Print Assumptions normalize_stable.
