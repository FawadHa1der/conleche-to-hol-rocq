(** The first replies select a single test of the marker line.
    Speculating both possible values of the signal on that line
    removes one round at the cost of a single extra query. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel WindowCount SignalRoute TriplePack
  JointDeepBounds PhaseDeepList PhaseDeepCore.
From Joint Require DepthRows DepthRay DepthTotal DepthTest GuardLimit
  MarkerSplit PeakMachine PeakStatic DeepRoster WinnerHeight Phases.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation amount := MarkerSplit.charge.
Local Abbreviation spare := DepthTest.spare.
Local Abbreviation bounded := WinnerHeight.bounded.
Local Abbreviation point := GuardLimit.point.
Local Abbreviation answer := PeakStatic.answer.

Definition start h k q := map (fun i=>line h k i q) (indices k).
Definition both h k q := point h :: line h k k q :: start h k q.
Definition book h k q qs rs j := DeepRoster.lookup qs rs (line h k j q).

Lemma seen h k q qs u : incl (start h k q) qs ->
  DepthRows.known h k q u (book h k q qs (answer qs u)).
Proof.
  intros sub j lt. unfold book. apply (@DeepRoster.replay qs u). apply sub.
  apply in_map_iff. exists j. split;[reflexivity|apply in_seq;lia].
Qed.

Lemma start_fit h k q : 1<=q -> bounded q (start h k q) /\ length (start h k q)=k.
Proof.
  intro big. unfold start,indices. split;[|now rewrite length_map,length_seq].
  apply Forall_forall. intros x mem. apply in_map_iff in mem as [i [<- _]].
  apply line_ok;lia.
Qed.

Definition middle h k q rs := probe h k q (book h k q (start h k q) rs).
Definition final h k q rs ss :=
  finish h k q (book h k q (start h k q) rs) (hd 0 ss).

Theorem adaptive h k D : 0<h -> S (width h k)<=D ->
  Phases.three h k D (amount h k+2) (S (S D)).
Proof.
  intros pos deep. set (q:=S (S D)).
  destruct (@start_fit h k q ltac:(unfold q;lia)) as [small len].
  exists (start h k q),(fun rs=>[middle h k q rs]),
    (fun rs ss=>fst (final h k q rs ss)),(fun rs ss=>snd (final h k q rs ss)).
  split;[exact small|]. split.
  - intro rs. constructor;[apply probe_fit;unfold q;lia|constructor].
  - split.
    + intros rs ss. unfold final. pose proof (proj1 (@DepthTotal.room h k pos)).
      destruct (@finish_fit h k q (book h k q (start h k q) rs) (hd 0 ss) pos
        ltac:(unfold q;lia)) as [count height].
      split;[cbn [length];unfold spare in count;lia|exact height].
    + intros u wf dep. apply finish_ok;[exact pos|exact wf| |apply seen,incl_refl].
      replace q with (DepthRay.height h k D) by (unfold DepthRay.height,q;lia).
      now apply DepthRay.ceiling.
Qed.

Definition parallel h k q rs :=
  let qs:=both h k q in let f:=book h k q qs rs in
  finish h k q f (DeepRoster.lookup qs rs (probe h k q f)).

Theorem speculate h k D : 0<h -> S (width h k)<=D ->
  Phases.two h k D (amount h k+3) (S (S D)).
Proof.
  intros pos deep. set (q:=S (S D)).
  destruct (@start_fit h k q ltac:(unfold q;lia)) as [small len].
  exists (both h k q),(fun rs=>fst (parallel h k q rs)),(fun rs=>snd (parallel h k q rs)).
  split.
  - constructor;[rewrite GuardLimit.point_eq;apply repeat_ok;unfold q;lia|].
    constructor;[apply line_ok;unfold q;lia|exact small].
  - split.
    + intro rs. pose proof (proj1 (@DepthTotal.room h k pos)).
      assert (fit:ready q (S (spare h k)) (parallel h k q rs))
        by (apply finish_fit;unfold q;lia).
      destruct fit as [count height]. split;[|exact height].
      replace (length (both h k q)) with (S (S k)).
      * unfold spare in count;lia.
      * cbn [both length]. now rewrite len.
    + intros u wf dep. change (ask (parallel h k q (answer (both h k q) u)) u <-> PeakMachine.total h k u).
      unfold parallel. cbv zeta.
      rewrite (@DeepRoster.replay (both h k q) u (probe _ _ _ _)).
      * apply finish_ok;[exact pos|exact wf| |].
        -- replace q with (DepthRay.height h k D) by (unfold DepthRay.height,q;lia).
           now apply DepthRay.ceiling.
        -- apply seen. intros x mem. now right;right.
      * unfold probe,both. destruct (DepthGather.first _ _ _);cbn [In];auto.
Qed.

Theorem upper h k D : 0<h -> 0<k -> S (width h k)<=D ->
  Phases.three h k D (amount h k+2) (S (S D)) /\
  Phases.two h k D (amount h k+3) (S (S D)).
Proof. intros. split;[now apply adaptive|now apply speculate]. Qed.

Print Assumptions seen.
Print Assumptions start_fit.
Print Assumptions adaptive.
Print Assumptions speculate.
Print Assumptions upper.
