(** Probes with no outside coordinate active. Every marker mask
    contributes a query for each possible strict winner. The full
    mask uses the new high tests, so it cannot share the price or
    delayed line. A probe with no marker active is required too. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SparseGate SparseQueries SupportWeight WinnerPeak
  WinnerCount WindowCount WindowGuard MarkerCount MarkerWorld MarkerModel FlatList.
From Joint Require MarkerRepair WinnerErase WinnerLower WindowWorld DeepLower
  FlatPrice FaceMarkerTests.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation val := vlevel_eval.
Local Abbreviation full h := (repeat true h).

Lemma interior_off h k w i x :
  sees h k (false,(w,i)) x -> val x (outside h k)=0.
Proof.
  intro hit. destruct (Nat.eq_dec (val x (outside h k)) 0) as [eq|on];[exact eq|].
  pose proof (@MarkerRepair.cheaper h k x on).
  pose proof (WinnerErase.falls h w i x).
  unfold sees,variant,inner,MarkerWorld.base,WindowWorld.base,WindowWorld.wrap in hit.
  cbn [vlevel_eval] in hit. unfold vlevel_imax_nat in hit.
  destruct (val x (outside h k));lia.
Qed.

Definition tracks h (a:word*nat) x :=
  code h x=fst a /\ val x (other h (snd a))<val x (peak h).

Lemma winner h k D qs read : 0<h -> 0<k -> S (S (width h k))<=D ->
  works h k D qs read -> forall a, In a (pool h) ->
  exists x,In x qs /\ val x (outside h k)=0 /\ tracks h a x /\
    (code h x=full h -> nth (h+k) x 0=0 /\ 1<val x (peak h)).
Proof.
  intros pos ext deep ok [w i] mem. apply found in mem as [mw win]. apply lengths in mw.
  destruct (list_eq_dec Bool.bool_dec w (full h)) as [->|miss].
  - destruct (@FaceMarkerTests.probe h k D qs read i pos ext deep ok win)
      as (x & m & all & zero & big & best & off).
    exists x. split;[exact m|]. split;[exact off|]. split;[now split|auto].
  - assert (ticket:In (false,(w,i)) (tickets h k)).
    { apply MarkerCount.listed. apply WinnerLower.label. auto. }
    destruct (@DeepLower.ordinary h k D qs read pos ltac:(lia) ok _ ticket) as (x & m & hit).
    exists x. split;[exact m|]. split;[now apply (interior_off hit)|].
    apply interior in hit as [mask best]. split;[now split|congruence].
Qed.

Theorem lower h k D qs read :
  0<h -> 0<k -> S (S (width h k))<=D -> works h k D qs read ->
  h*2^(h-1)+3<=length (filter (fun x=>val x (outside h k)=?0) qs).
Proof.
  intros pos ext deep ok.
  destruct (@FlatPrice.origin h k D qs read ltac:(lia) ok) as (z & inz & zero).
  pose proof (@DeepLower.no_full h k z pos zero) as empty.
  pose proof (@WindowGuard.outside_le h k (h+k) z ltac:(lia)).
  pose proof (@WindowGuard.peak_le h (h+k) z ltac:(lia)).
  destruct (@DeepLower.high_line h k D qs read pos ext ok)
    as (u & inu & fu & ou & higher & up).
  destruct (@FaceMarkerTests.price_pair h k D qs read pos ext deep ok)
    as (p & inp & fp & low & cap & op).
  set (rows:=filter (fun x=>val x (outside h k)=?0) qs).
  assert (keep:forall x,In x qs -> val x (outside h k)=0 -> In x rows).
  { intros x m off. apply filter_In. split;[exact m|now apply Nat.eqb_eq]. }
  destruct (@DeepLower.remove_one z rows (keep z inz ltac:(lia))) as (zs & lz & kz).
  destruct (@DeepLower.remove_one u zs (kz u (keep u inu ou) ltac:(congruence)))
    as (us & lu & ku).
  destruct (@DeepLower.remove_one p us
    (ku p (kz p (keep p inp op) ltac:(congruence)) ltac:(intro eq;subst p;lia)))
    as (ps & lp & kp).
  assert (bound:length (pool h)<=length ps).
  { apply (@WinnerCount.pack _ _ (tracks h) _ (WinnerCount.distinct h)).
    - intros [w i] [v j] x _ _ [aw a] [bv b]. cbn [fst snd] in *.
      now rewrite <-aw,<-bv,(@WinnerLower.unique _ _ _ _ a b).
    - intros a mem. destruct (@winner h k D qs read pos ext deep ok a mem)
        as (x & m & off & track & hot).
      exists x. split;[|exact track]. destruct track as [_ best].
      apply kp;[apply ku;[apply kz;[now apply keep|]|]|].
      + intro eq. subst x. lia.
      + intro eq. subst x. specialize (hot fu). lia.
      + intro eq. subst x. specialize (hot fp). lia. }
  rewrite WinnerCount.count in bound. lia.
Qed.

Print Assumptions interior_off.
Print Assumptions winner.
Print Assumptions lower.
