(** Static samples cannot see unbounded signal dependence. Both inputs
    below realize every numerical rank, with exactly the same public
    output and the same values on any prescribed finite test list. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch
  SharedBounds SharedSpectrum SupportWeight WinnerErase WinnerFocus WindowCount
  WindowGuard WindowWorld BlindRowMachine MarkerWorld PeakCuts.
From Joint Require SignalRoute PeakSpectrum GuardSignal GuardLimit.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.

Definition game h k u := env (h+k) u (out h k).
Definition escape h k u := escapes (fun _ => u) [(nameF,out h k)].
Definition answer qs u := map (fun xs => val xs u) qs.

(** A single ordinary coordinate crosses every cut. A positive
    coordinate costs strictly more than its height in the output. *)
Lemma axis h k i t : i<h+k -> t<val (SignalRoute.spike i t) (out h k).
Proof.
  intro lt. set (xs:=SignalRoute.spike i t).
  assert (at_i : nth i xs 0=t) by (unfold xs;now rewrite SignalRoute.slot,Nat.eqb_refl).
  destruct t as [|t].
  - unfold out,WindowWorld.out. cbn [vlevel_eval]. rewrite strat_numeral_eval. lia.
  - destruct (lt_dec i h) as [marker|outer].
    + pose proof (@SignalRoute.peak_lower h xs i marker).
      unfold out. cbn [vlevel_eval]. rewrite payment by lia. lia.
    + pose proof (@SignalRoute.outer_lower h k xs (i-h) ltac:(lia)) as hit.
      replace (h+(i-h)) with i in hit by lia.
      pose proof (@SignalRoute.peak_lower (width h k) xs i ltac:(unfold width;lia)).
      unfold out,WindowWorld.out,WindowWorld.base,wrap. cbn [vlevel_eval].
      rewrite (@payment (width h k) xs) by lia.
      unfold vlevel_imax_nat. destruct (val xs (outside h k));lia.
Qed.

Lemma every h k i u : i<h+k -> vlevel_wf (width h k) u ->
  (forall t, val (SignalRoute.spike i t) u<=t) -> numerical (game h k u).
Proof.
  intros lt wf le. apply (@PeakSpectrum.all h k u wf).
  unfold top,env. pose proof (@valid_one (h+k) u (out h k) wf
    (proj2 (proj2 (proj2 (MarkerWorld.formed_all h k [] 0))))) as ok.
  rewrite (rank_exact ok). intros t _. apply crosses_hit.
  exists (SignalRoute.spike i t). split;[apply le|now apply axis].
Qed.

(** A depth-zero input suffices to separate every numerical rank
    from total collapse, even with just one ordinary coordinate. *)
Theorem infinite h k : 0<h+k ->
  let u:=peak (width h k) in
  vlevel_wf (width h k) u /\ top h k u /\ numerical (game h k u) /\
  ~escape h k u /\ ~collapsed (game h k u).
Proof.
  intro pos. set (u:=peak (width h k)).
  assert (wf : vlevel_wf (width h k) u)
    by exact (proj1 (@formed _ _ VLZero (le_n _) I)).
  assert (yes : numerical (game h k u)).
  { apply (@every h k 0 u pos wf). intro t. apply SignalRoute.peak_cap.
    intros i _. rewrite SignalRoute.slot. destruct (i=?0);lia. }
  assert (no : ~escape h k u).
  { intros (n & v & xs & [eq|[]] & diff). injection eq as <- <-.
    revert diff. apply Nat.le_ngt.
    apply (@SignalRoute.upper (width h k));[exact (proj2 (proj2 (proj2 (MarkerWorld.formed_all h k [] 0))))|].
    intros i lt. now apply SignalRoute.peak_lower. }
  split;[exact wf|]. split;[apply (@PeakSpectrum.all h k u wf),yes|].
  split;[assumption|]. split;[assumption|].
  unfold game. rewrite (@PeakSpectrum.total h k u wf). intros [_ hit]. contradiction.
Qed.

(** Charge t on the outside routes in both inputs. On the full-marker
    route hide the charge at all signal heights through H. *)
Definition free h k H :=
  VLMax (VLMax (peak (h+k)) (VLIMax (VLParam (h+k)) (outside h k)))
        (gate h (strat_numeral H)).
Definition charged h k H := VLMax (free h k H) (gate h (VLParam (h+k))).

Lemma scoped h k H :
  vlevel_wf (width h k) (free h k H) /\ vlevel_wf (width h k) (charged h k H).
Proof.
  assert (small : h<=width h k) by (unfold width;lia).
  assert (wf : vlevel_wf (width h k) (free h k H)).
  { split.
    - split;[exact (proj1 (@formed _ _ VLZero (Nat.le_succ_diag_r _) I))|].
      split;[exact (le_n _)|apply outside_wf;unfold width;lia].
    - exact (proj2 (proj2 (@formed _ _ _ small
        (vlevel_wf_mono _ (Nat.le_0_l _) (strat_numeral_wf H))))). }
  split;[exact wf|]. split;[exact wf|].
  exact (proj2 (proj2 (@formed _ _ (VLParam (h+k)) small (le_n _)))).
Qed.

Lemma hidden h k H xs : nth (h+k) xs 0<=H ->
  val xs (free h k H)=val xs (charged h k H).
Proof.
  intro low. unfold charged,free. cbn [vlevel_eval]. symmetry. apply Nat.max_l.
  apply Nat.le_trans with (val xs (gate h (strat_numeral H)));[|apply Nat.le_max_r].
  revert low. generalize (h+k) as j. clear k. intro j. induction h as [|h ih];intro low.
  - cbn [gate vlevel_eval]. now rewrite strat_numeral_eval.
  - cbn [gate vlevel_eval]. specialize (ih low).
    unfold vlevel_imax_nat. destruct (nth h xs 0);lia.
Qed.

Lemma ranks h k H : 0<h -> 1<h+k ->
  numerical (game h k (free h k H)) /\ numerical (game h k (charged h k H)).
Proof.
  intros pos two. destruct (scoped h k H) as [wf wg].
  assert (both : forall t, val (SignalRoute.spike 1 t) (charged h k H)<=t).
  { intro t. set (xs:=SignalRoute.spike 1 t).
    assert (off : code h xs<>repeat true h).
    { intro full. pose proof (proj1 (GuardLimit.full h xs) full 0 pos) as hit.
      unfold xs in hit. rewrite SignalRoute.slot in hit. exact (Nat.lt_irrefl _ hit). }
    assert (bound : val xs (peak (h+k))<=t).
    { apply SignalRoute.peak_cap. intros i _. unfold xs. rewrite SignalRoute.slot.
      destruct (i=?1);lia. }
    assert (low : nth (h+k) xs 0=0).
    { unfold xs. rewrite SignalRoute.slot. destruct (Nat.eqb_spec (h+k) 1);lia. }
    pose proof (@outside_le h k (h+k) xs (le_n _)).
    pose proof (@peak_le h (h+k) xs ltac:(lia)).
    pose proof (proj2 (SupportWeight.signal h xs (strat_numeral H)) off).
    pose proof (proj2 (SupportWeight.signal h xs (VLParam (h+k))) off).
    unfold charged,free. cbn [vlevel_eval]. unfold vlevel_imax_nat.
    destruct (val xs (outside h k));lia. }
  split;[apply (@every h k 1 _ two wf)|exact (@every h k 1 _ two wg both)].
  intro t. specialize (both t). unfold charged in both. cbn [vlevel_eval] in both. lia.
Qed.

Lemma open_ray h k H : escape h k (free h k H).
Proof.
  set (t:=S (S H + depth (out h k))).
  set (xs:=SignalRoute.line h k k t).
  assert (bound : val xs (peak (h+k))<=1).
  { apply SignalRoute.peak_cap. intros i lt. unfold xs.
    rewrite SignalRoute.last,GuardSignal.blocks.
    destruct (Nat.ltb_spec i h),(Nat.eqb_spec i (h+k));lia. }
  assert (quiet : val xs (outside h k)=0).
  { apply GuardSignal.outside_zero. intros i span. unfold xs.
    rewrite SignalRoute.last,GuardSignal.blocks.
    destruct (Nat.ltb_spec i h),(Nat.eqb_spec i (h+k));lia. }
  pose proof (@peak_le h (h+k) xs ltac:(lia)).
  pose proof (WindowGuard.cap h xs (strat_numeral H)) as cap.
  rewrite strat_numeral_eval in cap.
  assert (high : t<=val xs (out h k)) by apply SignalRoute.pays_line.
  exists nameF,(out h k),xs. split;[now left|].
  unfold gap,free. cbn [vlevel_eval]. rewrite quiet. cbn [vlevel_imax_nat]. unfold t in high. lia.
Qed.

Lemma sealed h k H : ~escape h k (charged h k H).
Proof.
  intros (n & v & xs & [eq|[]] & diff). injection eq as <- <-.
  assert (pays : forall i,i<h+k -> nth i xs 0<=val xs (charged h k H)).
  { intros i lt. unfold charged,free. cbn [vlevel_eval].
    pose proof (@SignalRoute.peak_lower (h+k) xs i lt). lia. }
  destruct (@SignalRoute.needs h k _ xs diff pays) as [high [full|live]].
  - pose proof (proj1 (proj1 (SupportWeight.signal h xs (VLParam (h+k))) full)) as pay.
    unfold charged in high. cbn [vlevel_eval] in pay,high. lia.
  - unfold charged,free in high. cbn [vlevel_eval] in high. unfold vlevel_imax_nat in high.
    destruct (val xs (outside h k));lia.
Qed.

Theorem different h k H : 0<h -> 1<h+k ->
  collapsed (game h k (free h k H)) /\ ~collapsed (game h k (charged h k H)).
Proof.
  intros pos two. destruct (scoped h k H) as [wf wg].
  unfold game. rewrite (@PeakSpectrum.total h k _ wf),(@PeakSpectrum.total h k _ wg).
  split.
  - split;[apply (@PeakSpectrum.all h k _ wf)|apply open_ray].
    exact (proj1 (@ranks h k H pos two)).
  - intros [_ hit]. exact (@sealed h k H hit).
Qed.

Definition height h k qs := fold_right Nat.max 0 (map (fun xs => nth (h+k) xs 0) qs).

Lemma matching h k qs :
  let H:=height h k qs in answer qs (free h k H)=answer qs (charged h k H).
Proof.
  cbv zeta. unfold answer. apply map_ext_in. intros xs mem. apply hidden.
  unfold height. induction qs as [|z qs ih];[contradiction|].
  cbn [map fold_right]. destruct mem as [<-|m];[apply Nat.le_max_l|].
  specialize (ih m). lia.
Qed.

(** Equal input depths as well, although the required depth H depends
    on the sample list. The depth is not bounded in advance. *)
Lemma depths h k H : depth (free h k H)=H /\ depth (charged h k H)=H.
Proof.
  unfold charged,free. cbn [depth].
  rewrite !peak0,!gates,numeral,outer0. cbn [depth]. lia.
Qed.

Theorem pair h k qs : 0<h -> 1<h+k ->
  exists u v, vlevel_wf (width h k) u /\ vlevel_wf (width h k) v /\
    depth u=depth v /\ answer qs u=answer qs v /\
    numerical (game h k u) /\ numerical (game h k v) /\
    escape h k u /\ ~escape h k v /\
    collapsed (game h k u) /\ ~collapsed (game h k v).
Proof.
  intros pos two. set (H:=height h k qs).
  exists (free h k H),(charged h k H).
  destruct (scoped h k H) as [wf wg]. destruct (depths h k H) as [a b].
  destruct (@ranks h k H pos two) as [left right].
  split;[assumption|]. split;[assumption|]. split;[congruence|].
  split;[exact (matching h k qs)|]. split;[assumption|]. split;[assumption|].
  split;[apply open_ray|]. split;[apply sealed|]. now apply different.
Qed.

(** Even with a promise of all numerical ranks, no postprocessing of
    these answers decides the target. No computability assumption. *)
Definition decides h k qs (P:VLevel->Prop) :=
  exists accept:list nat->Prop, forall u, vlevel_wf (width h k) u ->
    numerical (game h k u) -> (accept (answer qs u) <-> P u).

Theorem impossible h k qs : 0<h -> 1<h+k ->
  ~decides h k qs (escape h k) /\ ~decides h k qs (fun u=>collapsed (game h k u)).
Proof.
  intros pos two. destruct (@pair h k qs pos two) as
    (u & v & wu & wv & _ & eq & nu & nv & eu & ev & cu & cv).
  split;intros [accept tests].
  - apply ev,(tests _ wv nv). rewrite <-eq. now apply (tests _ wu nu).
  - apply cv,(tests _ wv nv). rewrite <-eq. now apply (tests _ wu nu).
Qed.

(** Without the numerical promise, escape alone already obstructs
    every fixed list, even when there is no spare ordinary slot. *)
Theorem escape_only h k qs :
  ~exists accept:list nat->Prop, forall u, vlevel_wf (width h k) u ->
    (accept (answer qs u) <-> escape h k u).
Proof.
  intros [accept tests]. destruct (scoped h k (height h k qs)) as [wf wg].
  apply (@sealed h k (height h k qs)),(tests _ wg).
  rewrite <-(matching h k qs). apply (tests _ wf),open_ray.
Qed.

Print Assumptions axis.
Print Assumptions every.
Print Assumptions infinite.
Print Assumptions scoped.
Print Assumptions hidden.
Print Assumptions ranks.
Print Assumptions open_ray.
Print Assumptions sealed.
Print Assumptions different.
Print Assumptions matching.
Print Assumptions depths.
Print Assumptions pair.
Print Assumptions impossible.
Print Assumptions escape_only.
