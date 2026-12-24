(** Deep fixed lists with at least two markers and no outside
    coordinates. A constant signal line also supplies the point price. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum ZeroFace SparseGate SparseQueries HiddenModel HiddenCount SupportWeight
  WinnerPeak WinnerErase WinnerFocus WinnerWorld WinnerCount WinnerLower WindowCount
  WindowGuard WindowWorld BlindRowMachine BothTotal MarkerWorld PeakCuts
  SignalRoute SignalRouteFast SignalRouteBoard SignalRoutePay SignalRouteGame.
From Joint Require GuardLimit GuardSignal FilterHeavy FilterTotal FilterLight PeakMachine
  DepthSmall DepthFloor DepthTotal EscapePack EscapeLock.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
Local Abbreviation total := PeakMachine.total.
Local Unset Lia Cache.
From Joint Require Import WinnerHeight.
From Joint Require FlatUpper FlatCost FlatZero RangeTotal SignalCap.

From Joint Require Import JointDeepBounds.

From Joint Require Import FlatList.
From Joint Require FlatFixed FlatPrice SignalExact PeakStatic JointFlat.

Local Abbreviation answer := PeakStatic.answer.
From Joint Require Import FilterHit JointFlatList.
From Joint Require GuardRank GuardCover GuardFocus MarkerCount MarkerSplit
  PeakSpectrum FilterReuse JointDeepRows.

Local Abbreviation point := GuardLimit.point.
Local Abbreviation amount := MarkerSplit.charge.
Local Abbreviation low h := (S (width h 0)).
Local Abbreviation high h := (S (S (width h 0))).

Definition rows h := map (GuardCover.readout h 0) (MarkerCount.tickets h 0).

Lemma singleton h i : 1<h -> i<h+0 ->
  exists x,In x (rows h) /\ 0<nth i x 0 /\ forall j,nth j x 0<=nth j (spike i (high h)) 0.
Proof.
  intros many lt. destruct (@FilterReuse.singleton h 0 i ltac:(lia) lt) as (x & mem & on & upper).
  exists x. split;[|auto]. destruct mem as [eq|ok];[|assumption]. subst x.
  set (j:=if i=?0 then 1 else 0).
  assert (l:j<h /\ j<>i) by (unfold j;destruct (Nat.eqb_spec i 0);lia).
  specialize (upper j). rewrite slot,(proj2 (Nat.eqb_neq _ _) (proj2 l)),
    (@GuardLimit.unit h j (proj1 l)) in upper. lia.
Qed.

Definition free h u := exists x, In x (rows h) /\ val x u=0 /\ 0<val x (peak (h+0)).
Lemma axes_iff h u : 1<h -> (free h u <-> axes h 0 u).
Proof.
  intro many. split.
  - intros (x & _ & off & live).
    destruct (@GuardFocus.attain (h+0) x 1 ltac:(lia) live) as (i & idx & on).
    exists i. split;[pose proof (WinnerFocus.size idx);now rewrite code_length in H|].
    pose proof (@GuardLimit.monotone u _ _ (@axis_le _ _ on)). lia.
  - intros (i & lt & off). destruct (@singleton h i many lt) as (x & mem & on & le).
    exists x. split;[assumption|].
    pose proof (@GuardLimit.monotone u _ _ le).
    pose proof (proj1 (@axis_test u i (high h) ltac:(lia)) off).
    pose proof (@peak_lower (h+0) x i lt). lia.
Qed.

Definition pass h u := exists x,In x (rows h) /\ val x u<=low h /\ low h<val x (out h 0).
Lemma low_iff h u : hit h 0 u (low h) <-> val (point h) u<=low h \/ pass h u.
Proof.
  unfold hit. rewrite GuardCover.sufficient. split.
  - intros (x & [eq|mem] & ok);[subst x;left;apply ok|right;now exists x].
  - intros [cheap|(x & mem & ok)].
    + exists (point h). split;[now left|exact (conj cheap (GuardLimit.high h 0))].
    + exists x. split;[now right|exact ok].
Qed.

Theorem decide h D u : 1<h -> vlevel_wf (width h 0) u -> depth u<=D ->
  let q:=S (S D) in let r:=val (line h 0 0 q) u in
  (total h 0 u <-> free h u \/ val [] u=0 /\ r<q /\ (r<=low h \/ pass h u)).
Proof.
  intros many wf dep q r. rewrite (axes_iff u many).
  assert (probe:route h 0 0 u <-> r<q).
  { apply ray_test. pose proof (@DepthSmall.bases h 0 u wf 0 ltac:(lia)). unfold q;lia. }
  assert (same:route h 0 0 u -> r=val (point h) u).
  { intro ok. unfold r. rewrite (proj1 (constant _ _ _ _) ok q). apply top_base. }
  split.
  - intro yes. apply classify in yes as (zero & lo & _ & [ax|[j [lt ok]]]);auto.
    replace j with 0 in ok by lia.
    right. rewrite <-probe,(same ok). (* point price recovered on the free branch *)
    split;[assumption|]. split;[assumption|]. now apply low_iff.
  - intros [ax|[zero [cheap hit]]];[now apply free_axis|].
    apply probe in cheap. rewrite (same cheap) in hit. apply low_iff in hit.
    apply classify;[assumption|]. split;[assumption|]. split;[assumption|]. split.
    + destruct (le_dec (val (point h) u) (low h)) as [lo|hi].
      * apply (@route_hit h 0 u _ 0 cheap). rewrite top_base. lia.
      * assert (rank:GuardRank.rank h 0 (env (h+0) u (out h 0))).
        { apply (@GuardRank.reach h 0 u wf). exact (conj zero hit). }
        apply (proj2 (proj1 (@top_iff h 0 u wf) (proj2 (@PeakSpectrum.partial h 0 u wf ltac:(lia)) rank))).
    + right. exists 0. auto.
Qed.

Lemma read_rows qs u (test:list nat->nat->bool) :
  existsb (fun z=>test (fst z) (snd z)) (List.combine qs (answer qs u))=true <->
  exists x, In x qs /\ test x (val x u)=true.
Proof.
  induction qs as [|x xs ih].
  - split;[discriminate|intros (y & [] & _)].
  - change ((test x (val x u) ||
      existsb (fun z=>test (fst z) (snd z)) (List.combine xs (answer xs u)))=true <-> exists y, In y (x::xs) /\ test y (val y u)=true).
    rewrite orb_true_iff,ih. split.
    + intros [yes|(y & mem & yes)];[exists x|exists y];auto using in_eq,in_cons.
    + intros (y & [eq|mem] & yes);[subst;auto|right;now exists y].
Qed.

Definition axis_read h x v := (v=?0) && (0<?val x (peak (h+0))).
Definition cut_read h x v := (v<=?low h) && (low h<?val x (out h 0)).
Definition read h D (rs:list nat) :=
  match rs with
  | z::r::vs =>
    let scan (test:list nat->nat->bool) :=
      existsb (fun e=>test (fst e) (snd e)) (List.combine (rows h) vs) in
    scan (axis_read h) || ((z=?0) && (r<?S (S D)) && ((r<=?low h) || scan (cut_read h)))
  | _=>false
  end.
Definition queries h D := []::line h 0 0 (S (S D))::rows h.

Lemma works_on h D : 1<h -> works h 0 D (queries h D) (read h D).
Proof.
  intros many u wf dep. rewrite (@decide h D u many wf dep).
  unfold queries,answer. cbn [map read]. fold (answer (rows h) u).
  rewrite orb_true_iff,!andb_true_iff,Nat.eqb_eq,Nat.ltb_lt,orb_true_iff,Nat.leb_le,
    (read_rows _ _ (axis_read h)),(read_rows _ _ (cut_read h)).
  unfold axis_read,cut_read,free,pass.
  setoid_rewrite andb_true_iff. setoid_rewrite Nat.eqb_eq.
  setoid_rewrite Nat.ltb_lt. setoid_rewrite Nat.leb_le. tauto.
Qed.

Lemma shape h D : 1<h -> width h 0<D ->
  length (queries h D)=amount h 0+2 /\ WinnerHeight.bounded (S (S D)) (queries h D).
Proof.
  intros many deep. split.
  - unfold queries,rows. cbn [length]. rewrite length_map,MarkerCount.count. unfold MarkerSplit.charge. lia.
  - constructor;[constructor|]. constructor;[apply line_ok;lia|].
    apply Forall_forall. intros x mem. apply in_map_iff in mem as [t [<- _]].
    unfold GuardCover.readout,GuardFocus.probe. rewrite app_nil_r. apply JointDeepRows.focus_ok;lia.
Qed.

Theorem optimal h D n H : 1<h -> width h 0<D ->
  (fixed h 0 D n H <-> amount h 0+2<=n /\ S (S D)<=H).
Proof.
  intros many deep.
  assert (cap:SignalCap.cap h 0 D=S (S D)).
  { unfold SignalCap.cap. destruct (Nat.eqb_spec h 0),(Nat.eqb_spec (h+0) 1);auto;lia. }
  split.
  - intros (qs & f & <- & small & ok). split.
    + replace (amount h 0+2) with (RangeTotal.cost h 0 D).
      * apply (proj1 (@RangeTotal.optimal h 0 D _)). exists (ask qs f).
        intros u wf dep. rewrite (proj1 (plays qs f u)). now apply ok.
      * unfold RangeTotal.cost. rewrite (proj2 (Nat.eqb_neq h 0) ltac:(lia)),
          (proj2 (Nat.leb_gt D (width h 0)) deep). reflexivity.
    + rewrite <-cap. apply (proj1 (SignalExact.optimum h 0 D H)). now exists qs,f.
  - intros [count height]. destruct (@shape h D many deep) as [len low].
    set (qs:=queries h D) in *. set (f:=read h D).
    exists (qs++repeat [] (n-length qs)),(fun rs=>f (firstn (length qs) rs)).
    split;[rewrite length_app,repeat_length;lia|]. split.
    + apply Forall_app. split;[exact (WinnerHeight.monotone height low)|].
      generalize (n-length qs) as m. intro m. induction m;[constructor|].
      constructor;[constructor|assumption].
    + intros u wf dep. unfold answer. rewrite map_app. replace (length qs) with
        (length (map (fun x=>val x u) qs)) by apply length_map.
      rewrite firstn_app,firstn_all,Nat.sub_diag,firstn_O,app_nil_r.
      exact (@works_on h D many u wf dep).
Qed.

Theorem exact h D n H : 1<h -> width h 0<D ->
  ((exists qs (f:list nat->bool),length qs=n /\ WinnerHeight.bounded H qs /\
    forall u,vlevel_wf (width h 0) u -> depth u=D ->
      (f (answer qs u)=true <-> total h 0 u)) <-> amount h 0+2<=n /\ S (S D)<=H).
Proof.
  intros many deep. rewrite <-(@optimal h D n H many deep).
  split;intros (qs & f & len & sm & ok);exists qs,f;
    split;[exact len| |exact len|];split;[exact sm| |exact sm|];intros u wf dep.
  - specialize (ok (DepthFloor.pad D u) (DepthFloor.pad_scoped D wf) (DepthFloor.pad_depth dep)).
    rewrite FlatFixed.pad,(@DepthFloor.pad_total h 0 D u wf) in ok. exact ok.
  - apply ok;auto;lia.
Qed.

Print Assumptions singleton.
Print Assumptions axes_iff.
Print Assumptions low_iff.
Print Assumptions decide.
Print Assumptions read_rows.
Print Assumptions works_on.
Print Assumptions shape.
Print Assumptions optimal.
Print Assumptions exact.
