(** At the genuinely dependent leaf, the predicate type has a
    nonzero universe. It lies on a left edge, so the return universe
    still vanishes. The two new right turns quadruple the output
    length at positive offset. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes.
From Joint Require Import ShapeBase.
From Joint Require LevelNormalize.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition branch := LIMax LZero (LIMax (LIMax LZero (LSucc LZero)) LZero).
Fixpoint univ t :=
  match t with leaf => branch | fork a b => LIMax (univ a) (univ b) end.
Definition kind t := univ (fork t t).
Definition spine t := 2 + right_depth t.

Lemma profile t a : snd (LevelNormalize.profile (univ t)) a = S (spine t).
Proof.
  revert a. induction t as [|l _ r ih];intro a;[reflexivity|].
  cbn [univ LevelNormalize.profile snd right_depth]. now rewrite !ih,Nat.max_id.
Qed.

Lemma fuel t : LevelNormalize.cost (kind t) = S (spine t).
Proof. unfold LevelNormalize.cost,kind. cbn [univ LevelNormalize.profile fst]. apply profile. Qed.

Lemma clean t : level_has_meta (univ t) = false.
Proof. induction t;[reflexivity|]. cbn [univ level_has_meta]. now rewrite IHt1,IHt2. Qed.

Definition copies t p k :=
  match k with 0 => [] | S _ => repeat (SubConst p k) (2^spine t) end.

Lemma expand t a p k f :
  normalize_aux f (LIMax a (univ t)) p k =
  if S (spine t) <=? f then Accept (copies t p k) else Decline OutOfFuel.
Proof.
  revert a f. induction t as [|l _ r ih];intros a [|f];try reflexivity.
  - destruct f as [|[|f]];[reflexivity|reflexivity|].
    destruct k;reflexivity.
  - cbn [univ normalize_aux right_depth]. rewrite !ih.
    change (S (spine (fork l r)) <=? S f) with (S (spine r) <=? f).
    destruct (S (spine r) <=? f).
    + unfold combine_levels. cbn [Syntax.bind]. unfold copies.
      destruct k;[reflexivity|]. change (spine (fork l r)) with (S (spine r)). cbn [Nat.pow].
      rewrite <-repeat_app. cbn [Nat.mul]. now rewrite Nat.add_0_r.
    + reflexivity.
Qed.

Lemma normal t f k :
  normalize_aux f (kind t) [] k =
    if S (spine t) <=? f then Accept (copies t [] k) else Decline OutOfFuel.
Proof. apply expand. Qed.

Lemma zero t f :
  level_equiv f (kind t) LZero =
    if S (spine t) <=? f then Accept true else Decline OutOfFuel.
Proof.
  unfold level_equiv,normalize_level. unfold kind at 1. rewrite clean,normal.
  destruct f as [|f];[reflexivity|]. destruct (S (spine t) <=? S f);reflexivity.
Qed.

Lemma reverse_zero t f :
  level_equiv f LZero (kind t) =
    if S (spine t) <=? f then Accept true else Decline OutOfFuel.
Proof.
  unfold level_equiv,normalize_level. unfold kind at 1. rewrite clean,normal.
  destruct f as [|f];[reflexivity|]. destruct (S (spine t) <=? S f);reflexivity.
Qed.

Lemma higher t f :
  level_equiv f (LSucc (kind t)) LZero =
    if S (S (spine t)) <=? f then Accept false else Decline OutOfFuel.
Proof.
  unfold level_equiv,normalize_level. cbn [level_has_meta]. unfold kind at 1. rewrite clean.
  destruct f as [|f];[reflexivity|]. cbn [normalize_aux]. rewrite normal.
  change (S (S (spine t)) <=? S f) with (S (spine t) <=? f).
  destruct (S (spine t) <=? f);[|reflexivity].
  assert (pos : 2^spine t <> 0) by (apply Nat.pow_nonzero;lia).
  unfold copies. destruct (2^spine t) as [|n];[contradiction|reflexivity].
Qed.

Lemma constants n :
  sublevels_le (repeat (SubConst [] 1) (S n)) [SubConst [] 1] = true.
Proof. induction n;[reflexivity|exact IHn]. Qed.

Lemma succ t f :
  level_equiv f (LSucc (kind t)) (LSucc LZero) =
    if S (S (spine t)) <=? f then Accept true else Decline OutOfFuel.
Proof.
  unfold level_equiv,normalize_level. cbn [level_has_meta]. unfold kind at 1. rewrite clean.
  destruct f as [|f];[reflexivity|]. cbn [normalize_aux]. rewrite normal.
  destruct f as [|f];[reflexivity|].
  change (S (S (spine t)) <=? S (S f)) with (S (spine t) <=? S f).
  destruct (S (spine t) <=? S f);[|reflexivity].
  assert (pos : 2^spine t <> 0) by (apply Nat.pow_nonzero;lia).
  unfold copies. destruct (2^spine t) as [|n];[contradiction|].
  cbn [Syntax.bind const_atom normalize_aux]. rewrite constants. reflexivity.
Qed.

Print Assumptions profile.
Print Assumptions fuel.
Print Assumptions clean.
Print Assumptions expand.
Print Assumptions normal.
Print Assumptions zero.
Print Assumptions reverse_zero.
Print Assumptions higher.
Print Assumptions constants.
Print Assumptions succ.
