(** Exact joint frontier when the first batch must contain the
    marker price. This holds for every intermediate depth promise.
    The upper bound speculates both queries on the marker line. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel WindowCount JointDeepBounds PhaseDeepList
  PhaseDeepCore PhaseDeep.
From Joint Require DepthRay DepthTotal DepthTest DepthFloor GuardLimit FlatFixed
  MarkerSplit PeakMachine PeakStatic DeepRoster WinnerHeight DepthGather
  Phases PhaseSerial PhasePrice SignalCap.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation amount := MarkerSplit.charge.
Local Abbreviation spare := DepthTest.spare.
Local Abbreviation bounded := WinnerHeight.bounded.
Local Abbreviation point := GuardLimit.point.
Local Abbreviation answer := PeakStatic.answer.
Local Abbreviation total := PeakMachine.total.

Definition upfront h k (P:VLevel->Prop) n H :=
  exists (xs:list (list nat)) (ys:list nat->list (list nat))
         (read:list nat->list nat->bool),
  In (point h) xs /\ bounded H xs /\
  (forall rs,length xs+length (ys rs)<=n /\ bounded H (ys rs)) /\
  forall u,vlevel_wf (width h k) u -> P u ->
    let rs:=answer xs u in
    (read rs (answer (ys rs) u)=true <-> total h k u).

Section Promise.
Variables (h k D n H:nat) (P:VLevel->Prop).
Hypotheses (pos:0<h) (live:0<k) (deep:width h k<D).
Hypotheses (inc:forall u,depth u=D -> P u) (limit:forall u,P u -> depth u<=D).

Lemma necessary : upfront h k P n H -> amount h k+3<=n /\ S (S D)<=H.
Proof.
  intros (xs & ys & read & mem & small & budget & ok).
  assert (valid:forall u,vlevel_wf (width h k) u -> depth u<=D ->
    let rs:=answer xs u in read rs (answer (ys rs) u)=true <-> total h k u).
  { intros u wf dep. specialize (ok (DepthFloor.pad D u) (DepthFloor.pad_scoped D wf)
      (@inc _ (DepthFloor.pad_depth dep))).
    cbv zeta in *. rewrite !FlatFixed.pad,(@DepthFloor.pad_total h k D u wf) in ok. exact ok. }
  split.
  - exact (@PhasePrice.price h k D xs ys read pos deep valid n live mem
      (fun rs=>proj1 (budget rs))).
  - assert (two:Phases.two h k D n H) by (exists xs,ys,read;auto).
    pose proof (proj2 (PhaseSerial.two_lower two)) as ht. unfold SignalCap.cap in ht.
    rewrite (proj2 (Nat.eqb_neq h 0) ltac:(lia)),
      (proj2 (Nat.eqb_neq (h+k) 1) ltac:(lia)) in ht. exact ht.
Qed.

Lemma sufficient : amount h k+3<=n -> S (S D)<=H -> upfront h k P n H.
Proof.
  intros len ht. set (q:=S (S D)).
  destruct (@start_fit h k q ltac:(unfold q;lia)) as [small count].
  exists (both h k q),(fun rs=>fst (parallel h k q rs)),(fun rs=>snd (parallel h k q rs)).
  split;[now left|]. split.
  - apply (WinnerHeight.monotone ht). constructor.
    + rewrite GuardLimit.point_eq;apply repeat_ok;lia.
    + constructor;[apply line_ok;lia|exact small].
  - split.
    + intro rs. pose proof (proj1 (@DepthTotal.room h k pos)).
      assert (fit:ready q (S (spare h k)) (parallel h k q rs))
        by (apply finish_fit;unfold q;lia).
      destruct fit as [size height]. split;[|exact (WinnerHeight.monotone ht height)].
      replace (length (both h k q)) with (S (S k)).
      * unfold spare in size;lia.
      * cbn [both length]. now rewrite count.
    + intros u wf promise. change (ask (parallel h k q (answer (both h k q) u)) u <-> total h k u).
      unfold parallel. cbv zeta.
      rewrite (@DeepRoster.replay (both h k q) u (probe _ _ _ _)).
      * apply finish_ok;[exact pos|exact wf| |].
        -- replace q with (DepthRay.height h k D) by (unfold DepthRay.height,q;lia).
           apply DepthRay.ceiling;[exact wf|now apply limit].
        -- apply seen. intros x mem. now right;right.
      * unfold probe,both. destruct (DepthGather.first _ _ _);cbn [In];auto.
Qed.

Theorem rectangle : upfront h k P n H <-> amount h k+3<=n /\ S (S D)<=H.
Proof. split;[exact necessary|intros [len ht];now apply sufficient]. Qed.
End Promise.

Print Assumptions necessary.
Print Assumptions sufficient.
Print Assumptions rectangle.
