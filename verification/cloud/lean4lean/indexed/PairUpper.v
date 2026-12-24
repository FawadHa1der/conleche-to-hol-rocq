(** Prefix tests followed by exact singleton tests. One call must
    remain after every prefix test to resolve the last bit on a hit. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Declarations.
From Joint Require Import PrefixMatchAlias ShapeHistoryWords ShapeAudit ShapePad.
From Joint Require ShapeTwo ShapePadGame PairTrace PairMask.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition detects_pairs p k :=
  forall z w, length z = k -> length w = k+2 ->
  (reply_at p w opaque (hide p (z ++ [true;true])) true (k+11) = Decline OutOfFuel
    <-> exists b, w = z ++ [true;b]).

(** Strategies have a fixed length, so pad a successful early answer
    with unused calls. No decision reads their responses. *)
Fixpoint keep p n (w:list bool) : strategy n :=
  match n with
  | 0 => finish w
  | S r => ask opaque (hide p w) true 0 (fun _ => keep p r w)
  end.

Lemma retained p n w x : execute p (keep p n w) x = w.
Proof. induction n;cbn [execute keep];auto. Qed.

Definition resolve p k n z : strategy (S n) :=
  ask opaque (hide p (z ++ [true;true])) true (12+(k+2)+p)
    (fun answer => keep p n (z ++ [true;ShapeTwo.accepted answer])).

Lemma resolved p k n z b : length z = k ->
  execute p (resolve p k n z) (z ++ [true;b]) = z ++ [true;b].
Proof.
  intro len. unfold resolve. cbn [execute]. rewrite retained.
  pose proof (@ShapePad.reveals p (z ++ [true;b]) (z ++ [true;true])
    (12+(k+2)+p) ltac:(rewrite length_app,len;cbn [length];lia)) as spec.
  destruct (reply_at p (z ++ [true;b]) opaque (hide p (z ++ [true;true]))
    true (12+(k+2)+p)) eqn:r.
  - symmetry. apply spec. eauto.
  - destruct b;[|reflexivity]. destruct (proj2 spec eq_refl) as [out bad]. discriminate.
  - destruct b;[|reflexivity]. destruct (proj2 spec eq_refl) as [out bad]. discriminate.
Qed.

Lemma flag_true a : ShapeTwo.flag a = true <-> a = Decline OutOfFuel.
Proof.
  destruct a as [| |[]];cbn [ShapeTwo.flag];split;intro h;try discriminate;auto.
Qed.

Fixpoint search p k m (tail:strategy (S m)) (ps:list (list bool))
    : strategy (S (length ps + m)) :=
  match ps as l return strategy (S (length l + m)) with
  | [] => tail
  | z::r => ask opaque (hide p (z ++ [true;true])) true (k+11)
      (fun answer => if ShapeTwo.flag answer
        then resolve p k (length r + m) z
        else search p k tail r)
  end.

Lemma searched p k m (tail:strategy (S m)) ps w :
  detects_pairs p k -> length w = k+2 ->
  (forall z, In z ps -> length z = k) ->
  ((forall z b, In z ps -> w <> z ++ [true;b]) -> execute p tail w = w) ->
  execute p (search p k tail ps) w = w.
Proof.
  intros probe len. induction ps as [|z r ih];intros widths last.
  - apply last. intros x b empty. contradiction.
  - cbn [search execute].
    assert (size : length z = k) by (apply widths;now left).
    pose proof (probe z w size len) as yes.
    destruct (ShapeTwo.flag (reply_at p w opaque (hide p (z ++ [true;true]))
      true (k+11))) eqn:ans.
    + apply flag_true,yes in ans as [b ->]. now apply resolved.
    + apply ih;[intros;apply widths;now right|].
      intro misses. apply last. intros x b [<-|hit] bad.
      * assert (ok : reply_at p w opaque (hide p (z ++ [true;true])) true (k+11)
                = Decline OutOfFuel) by (apply yes;eauto).
        apply flag_true in ok. congruence.
      * now apply (misses x b hit).
Qed.

Definition singles k :=
  map (fun z => z ++ [false;false]) (words k) ++
  map (fun z => z ++ [false;true]) (words k).

Lemma count_singles k : length (singles k) = 2 * 2^k.
Proof.
  unfold singles. rewrite length_app,!length_map,ShapeHistoryWords.count. lia.
Qed.

Lemma remaining k w : length w = k+2 ->
  (forall z b, In z (words k) -> w <> z ++ [true;b]) -> In w (singles k).
Proof.
  intros len miss. destruct (@PairTrace.split_word k w len) as [z [[|] [b [size eq]]]];
    assert (mem : In z (words k)) by (now apply ShapeHistoryWords.coverage).
  - exfalso. exact (miss z b mem eq).
  - unfold singles. apply in_app_iff. destruct b;[right|left];
      apply in_map_iff;exists z;auto.
Qed.

Theorem when_pairs p k : detects_pairs p k ->
  exists t:strategy (3 * 2^k - 1), solves_at p (k+2) t.
Proof.
  intro tests. pose proof (count_singles k) as size.
  pose proof (@remaining k) as rest.
  assert (pos : 0 < 2^k) by (pose proof (Nat.pow_nonzero 2 k ltac:(lia));lia).
  destruct (singles k) as [|d [|v vs]];cbn [length] in size;try lia.
  replace (3 * 2^k - 1) with (S (length (words k) + length vs))
    by (rewrite ShapeHistoryWords.count;lia).
  exists (search p k (ShapePadGame.batch p (k+2) (v::vs) d) (words k)).
  intros w len. apply searched;[assumption|assumption| |].
  - intros. now apply ShapeHistoryWords.coverage.
  - intro misses. refine (@ShapePadGame.found p (k+2) w (v::vs) d len _).
    destruct (rest w len misses) as [eq|test]; [left; symmetry; exact eq|now right].
Qed.

Theorem upper_short p k : p <= 27 ->
  exists t:strategy (3 * 2^k - 1), solves_at p (k+2) t.
Proof.
  intro pad. apply when_pairs. intros z w.
  exact (@PairMask.probe_short p k z w pad).
Qed.

Theorem upper k :
  exists t:strategy (3 * 2^k - 1), solves_at 27 (k+2) t.
Proof. apply upper_short;lia. Qed.

Print Assumptions retained.
Print Assumptions resolved.
Print Assumptions flag_true.
Print Assumptions searched.
Print Assumptions count_singles.
Print Assumptions remaining.
Print Assumptions when_pairs.
Print Assumptions upper_short.
Print Assumptions upper.
