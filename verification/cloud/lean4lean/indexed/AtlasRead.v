(** The decoder need only recover one Boolean per ordinary ticket for
    each test. No assumption about recovering exact low values is used. *)
From Stdlib Require Import List Arith Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import WindowCount SupportWeight MarkerWorld PeakCuts SignalRoute.
From Joint Require MarkerCount GuardLimit GuardCover FilterReuse.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
Local Abbreviation bcut h k := (S (width h k)).
Local Abbreviation point := GuardLimit.point.
Local Abbreviation row := GuardCover.readout.
Local Abbreviation tickets := MarkerCount.tickets.

Definition passes h k (unit:nat) (f:MarkerCount.tag->bool) :=
  ((unit<=?bcut h k) && (bcut h k <? val (point h) (out h k))) ||
  existsb (fun t=>f t && (bcut h k <? val (row h k t) (out h k))) (tickets h k).

Definition free h k (unit:nat) (f:MarkerCount.tag->bool) :=
  ((unit=?0) && (0<?val (point h) (peak (h+k)))) ||
  existsb (fun t=>f t && (0<?val (row h k t) (peak (h+k)))) (tickets h k).

Lemma transfer {A B:Type} (xs:list A) (r:A->B) (f:A->bool) (g:B->bool) :
  (forall t,In t xs -> (f t=true <-> g (r t)=true)) ->
  (existsb f xs=true <-> existsb g (map r xs)=true).
Proof.
  intro agree. rewrite !existsb_exists. split.
  - intros (t & m & ok). exists (r t). split;[now apply in_map|now apply agree].
  - intros (x & m & ok). apply in_map_iff in m as (t & <- & m).
    exists t. split;[assumption|now apply agree].
Qed.

Lemma affordable h k u f :
  (forall t,In t (tickets h k) -> (f t=true <-> val (row h k t) u<=bcut h k)) ->
  (passes h k (val (point h) u) f=true <-> hit h k u (bcut h k)).
Proof.
  intro prices. rewrite <-(@FilterReuse.low_test h k u (fun x=>val x u) (fun x _=>eq_refl)).
  unfold passes,FilterReuse.passes,GuardCover.batch. cbn [existsb].
  rewrite !orb_true_iff. apply or_iff_compat_l. apply transfer.
  intros t m. now rewrite !andb_true_iff,Nat.leb_le,prices by assumption.
Qed.

Lemma zero h k u f : 0<h ->
  (forall t,In t (tickets h k) -> (f t=true <-> val (row h k t) u=0)) ->
  (free h k (val (point h) u) f=true <-> axes h k u).
Proof.
  intros pos zeros.
  rewrite <-(@FilterReuse.precost h k u (fun x=>val x u) pos (fun x _=>eq_refl)).
  unfold free,FilterReuse.free,GuardCover.batch. cbn [existsb].
  rewrite !orb_true_iff. apply or_iff_compat_l. apply transfer.
  intros t m. now rewrite !andb_true_iff,Nat.eqb_eq,zeros by assumption.
Qed.

Print Assumptions transfer.
Print Assumptions affordable.
Print Assumptions zero.
