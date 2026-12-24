(** An arbitrary adaptive two-query procedure sees at most four
    transcripts on five pairwise inequivalent diagonal inputs.
    Equal transcripts allow a mixed no-instance to pass. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel RayMinimum TwinRay TwinRayOracle.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import TwinAdaptive.

Definition X := VLParam 0.
Definition Y := VLParam 1.
Definition five := [X;Y;VLMax X Y;VLIMax X Y;VLIMax Y X].
Definition sig e := (val A e,val B e,val C e,val D e).

Lemma legal e : In e five -> exact_depth 2 0 e.
Proof.
  intros [<-|[<-|[<-|[<-|[<-|[]]]]]];unfold exact_depth;cbn;lia.
Qed.

Lemma different : NoDup (map sig five).
Proof. cbn. repeat constructor;cbn;intuition discriminate. Qed.

Definition bit xs u := val xs u =? val xs X.

Lemma recover xs e : In e five ->
  val xs e = if bit xs e then val xs X else val xs Y.
Proof.
  intro m. unfold bit. destruct (Nat.eqb_spec (val xs e) (val xs X));[assumption|].
  destruct m as [<-|[<-|[<-|[<-|[<-|[]]]]]];unfold X,Y in *;
    cbn [vlevel_eval] in *;unfold vlevel_imax_nat in *;
    destruct (nth 0 xs 0),(nth 1 xs 0);lia.
Qed.

Lemma transport {S T W:Type} (l:list S) (f:S -> T) (g:S -> W) :
  NoDup (map f l) -> (forall a b, In a l -> In b l -> g a = g b -> f a = f b) ->
  NoDup (map g l).
Proof.
  induction l as [|x l ih];intros uniq refl;[constructor|].
  inversion uniq as [|? ? fresh rest];subst. constructor.
  - intro m. destruct (proj1 (in_map_iff _ _ _) m) as [y [eq mem]].
    apply fresh. rewrite (refl x y (or_introl eq_refl) (or_intror mem) (eq_sym eq)).
    now apply in_map.
  - apply ih;[assumption|]. intros a b p q. exact (refl a b (or_intror p) (or_intror q)).
Qed.

Definition two (first:query) (second:answers -> query)
    (post:answers -> answers -> bool) (ask:oracle) :=
  let a := ask first in post a (ask (second a)).

Section Arbitrary.
Variable i:bool.
Variable first:query.
Variable second:answers -> query.
Variable post:answers -> answers -> bool.
Definition follow u := second (row u u u first).
Definition code u := (bit first u,bit (follow u) u).

Lemma same xs u v : In u five -> In v five -> bit xs u = bit xs v -> val xs u = val xs v.
Proof. intros x y b. now rewrite (recover xs x),(recover xs y),b. Qed.

Theorem impossible :
  ~ (forall u v w, exact_depth 2 0 u -> exact_depth 2 0 v -> exact_depth 2 0 w ->
    (two first second post (row u v w) = true <-> target i i u v w)).
Proof.
  intro ok. assert (dist : NoDup (map code five)).
  { refine (@transport _ _ _ five sig code different _).
    intros u v hu hv eq. unfold code in eq. injection eq as a b.
    pose proof (same hu hv a) as p.
    assert (q : follow v = follow u) by (unfold follow,row;now rewrite p).
    rewrite q in b. pose proof (same hu hv b) as r.
    assert (yes : two first second post (row u u u) = true).
    { apply (proj2 (ok u u u (legal hu) (legal hu) (legal hu))).
      unfold target,vlevel_equiv;auto. }
    assert (mix : two first second post (row u v u) = true).
    { unfold two. change (row u v u first) with (val first u,val first v,val first u).
      rewrite <-p. change (post (row u u u first) (row u v u (follow u)) = true).
      unfold row. rewrite <-r. exact yes. }
    pose proof (proj1 (proj1 (ok u v u (legal hu) (legal hv) (legal hu)) mix)) as e.
    unfold sig. now rewrite !e. }
  assert (cap : incl (map code five) [(true,true);(true,false);(false,true);(false,false)]).
  { intros [[] []] _;cbn;auto. }
  pose proof (NoDup_incl_length dist cap) as wrong. cbn in wrong. lia.
Qed.
End Arbitrary.

Theorem fixed i :
  length (suite 2 0 i i) = 4 /\
  forall tests f, decides 2 0 i i tests f -> 4 <= length tests.
Proof.
  destruct (minimum 2 0 i i) as [_ [len best]].
  replace (price 2 0 i i) with 4 in * by (destruct i;reflexivity). auto.
Qed.

Print Assumptions legal.
Print Assumptions different.
Print Assumptions recover.
Print Assumptions transport.
Print Assumptions same.
Print Assumptions impossible.
Print Assumptions fixed.
