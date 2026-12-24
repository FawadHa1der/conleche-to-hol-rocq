(** Minimum supports on which the public signal can grow. One
    outside slot suffices, or all markers and no outside slot. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Spectrum Unbounded Numerical StratClosed LimitDecl
  MultiDecl FlexDecl SharedDecl SharedTransfer SharedLevel SharedSearch SharedBounds
  SharedSpectrum ZeroFace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.
From Joint Require Import SparseGate SparseQueries HiddenModel HiddenCount.
From Joint Require Import SupportWeight.

From Joint Require SupportLadder.
From Joint Require Import WinnerPeak.
From Joint Require Import WinnerErase.
From Joint Require Import WinnerFocus.
From Joint Require Import WinnerWorld.
From Joint Require Import WinnerCount.
From Joint Require Import WinnerLower.
From Joint Require Import WindowCount WindowGuard.
From Joint Require Import WindowWorld BlindRowMachine BothTotal.
From Joint Require WinnerGame.

From Joint Require Import WindowLower WindowExact WindowExactCount.

From Joint Require WindowExactLower.
From Joint Require Import MarkerCount MarkerWorld.
From Joint Require MarkerRepair MarkerSplit.
From Joint Require Import MarkerModel.
From Joint Require GuardDrop GuardSignal GuardLimit GuardRay.

Definition spike i t := repeat 0 i ++ [t].
Definition axis i := spike i 1.
Definition line h k j t :=
  if j <? k then repeat 0 (h+j) ++ GuardSignal.ray 1 (k-S j) t
  else GuardSignal.ray h k t.
Definition route h k j u :=
  let m:=val (line h k j 0) u in val (line h k j (S m)) u<=m.

Lemma slot i t q : nth q (spike i t) 0=if q=?i then t else 0.
Proof.
  unfold spike. destruct (Nat.eqb_spec q i) as [->|ne].
  - replace i with (length (repeat 0 i)) at 1 by now rewrite repeat_length.
    apply nth_middle.
  - destruct (lt_dec q i) as [lt|gt].
    + rewrite app_nth1 by now rewrite repeat_length. apply nth_repeat.
    + rewrite nth_overflow;[reflexivity|rewrite length_app,repeat_length;cbn;lia].
Qed.

Lemma side h k j t i : j<k ->
  nth i (line h k j t) 0=if i=?h+j then 1 else if i=?h+k then t else 0.
Proof.
  intro lt. unfold line. rewrite (proj2 (Nat.ltb_lt j k) lt).
  destruct (lt_dec i (h+j)) as [left|right].
  - rewrite app_nth1 by now rewrite repeat_length. rewrite nth_repeat.
    destruct (Nat.eqb_spec i (h+j)),(Nat.eqb_spec i (h+k));lia.
  - rewrite app_nth2 by (rewrite repeat_length;lia). rewrite repeat_length,GuardSignal.blocks.
    destruct (Nat.ltb_spec (i-(h+j)) 1),(Nat.eqb_spec (i-(h+j)) (1+(k-S j))),
      (Nat.eqb_spec i (h+j)),(Nat.eqb_spec i (h+k));lia.
Qed.

Lemma last h k t : line h k k t=GuardSignal.ray h k t.
Proof. unfold line. now rewrite Nat.ltb_irrefl. Qed.

Lemma endpt h k j t : nth (h+k) (line h k j t) 0=t.
Proof.
  destruct (lt_dec j k) as [lt|ge].
  - rewrite side by assumption. rewrite Nat.eqb_refl. destruct (Nat.eqb_spec (h+k) (h+j));lia.
  - unfold line. rewrite (proj2 (Nat.ltb_ge j k) ltac:(lia)),GuardSignal.blocks,Nat.eqb_refl.
    destruct (Nat.ltb_spec (h+k) h);lia.
Qed.

Lemma fixed h k j t s i : i<>h+k ->
  nth i (line h k j t) 0=nth i (line h k j s) 0.
Proof.
  intro diff. destruct (lt_dec j k) as [lt|ge].
  - now rewrite !side,(proj2 (Nat.eqb_neq i _) diff) by assumption.
  - unfold line. now rewrite (proj2 (Nat.ltb_ge j k) ltac:(lia)),!GuardSignal.blocks,
      (proj2 (Nat.eqb_neq i _) diff).
Qed.

Lemma ext x y : (forall i,nth i x 0=nth i y 0) -> forall u, val x u=val y u.
Proof.
  intros eq u. apply Nat.le_antisymm;apply GuardLimit.monotone;intro;rewrite eq;lia.
Qed.

Lemma side_base h k j u : j<k -> val (line h k j 0) u=val (axis (h+j)) u.
Proof.
  intro lt. apply ext. intro i. unfold axis. rewrite side,slot by assumption.
  destruct (i=?h+k);reflexivity.
Qed.

Lemma top_base h k u : val (line h k k 0) u=val (GuardLimit.point h) u.
Proof.
  apply ext. intro i. rewrite last,GuardSignal.blocks. destruct (Nat.ltb_spec i h).
  - symmetry. now apply GuardLimit.unit.
  - rewrite GuardLimit.point_eq,nth_overflow by (rewrite repeat_length;lia).
    destruct (i=?h+k);reflexivity.
Qed.

(** One reading below the signal is equivalent to constancy on
    the entire ray. No syntax depth or input bound is required. *)
Lemma local h k j u t : val (line h k j t) u<t ->
  forall s, val (line h k j s) u=val (line h k j 0) u.
Proof.
  intro low.
  assert (sub : forall s, GuardSignal.covered (line h k j t) (line h k j s)).
  { intros s i. destruct (Nat.eq_dec i (h+k)) as [->|ne].
    - rewrite endpt. lia.
    - now rewrite (@fixed h k j t s i ne). }
  intro s. apply (@GuardSignal.locality u (line h k j t));[apply sub|apply sub|].
  intros i le. apply fixed. intro eq. subst i. rewrite endpt in le. lia.
Qed.

Theorem constant h k j u : route h k j u <->
  forall t, val (line h k j t) u=val (line h k j 0) u.
Proof.
  unfold route. cbv zeta. split.
  - intro le. exact (@local h k j u (S (val (line h k j 0) u)) ltac:(lia)).
  - intro flat. rewrite flat. lia.
Qed.

Lemma ray_test h k j u n : val (line h k j 0) u<n ->
  (route h k j u <-> val (line h k j n) u<n).
Proof.
  intro gt. rewrite constant. split;[intro flat;now rewrite flat|apply local].
Qed.

Lemma forced_le u xs i : ZeroFace.forced u i=true -> nth i xs 0<=val xs u.
Proof.
  induction u as [|u ih|a ih b jh|a ih b jh|j];cbn [ZeroFace.forced vlevel_eval];
    intro hit;try discriminate.
  - apply orb_true_iff in hit as [l|r];[specialize (ih l)|specialize (jh r)];lia.
  - specialize (jh hit). unfold vlevel_imax_nat. destruct (val xs b);lia.
  - now apply Nat.eqb_eq in hit as ->.
Qed.

Lemma axis_test u i t : 0<t ->
  (val (axis i) u=0 <-> val (spike i t) u=0).
Proof.
  intro pos. unfold axis. split;intro off;
    eapply GuardSignal.dormant;[|exact off| |exact off];
    intros q;rewrite !slot;destruct (q=?i);lia.
Qed.

Lemma obligate u i : val [] u=0 ->
  (0<val (axis i) u <-> forall xs, nth i xs 0<=val xs u).
Proof.
  intro zero. split.
  - intro positive. assert (forced : ZeroFace.forced u i=true).
    { destruct (ZeroFace.forced u i) eqn:e;[reflexivity|].
      assert (off : val (axis i) u=0).
      { apply ZeroFace.zero. split;[assumption|]. intros q hit. unfold axis. rewrite slot.
        destruct (Nat.eqb_spec q i);congruence. }
      lia. }
    intro xs. now apply forced_le.
  - intro bound. specialize (bound (axis i)). unfold axis in *. rewrite slot,Nat.eqb_refl in bound. lia.
Qed.

Lemma peak_cap d xs m : (forall i, i<d -> nth i xs 0<=m) -> val xs (peak d)<=m.
Proof.
  induction d as [|d ih];intro le;[apply Nat.le_0_l|].
  cbn [peak vlevel_eval]. apply Nat.max_lub;[apply ih|apply le;lia].
  intros;apply le;lia.
Qed.

Lemma peak_lower d xs i : i<d -> nth i xs 0<=val xs (peak d).
Proof.
  intro lt. pose proof (@WinnerPeak.included d d i xs lt ltac:(lia)).
  pose proof (proj1 (WinnerPeak.bounds d d xs)). lia.
Qed.

Lemma outer_lower h k xs j : j<k -> nth (h+j) xs 0<=val xs (outside h k).
Proof.
  induction k as [|k ih];intro lt;[lia|]. cbn [outside vlevel_eval].
  destruct (Nat.eq_dec j k) as [->|ne];[apply Nat.le_max_r|].
  specialize (ih ltac:(lia)). lia.
Qed.

Lemma pays h k xs : 0<val xs (outside h k) ->
  val xs (peak (width h k))<=val xs (out h k).
Proof.
  intro pos. pose proof (GuardDrop.covers (width h k) xs).
  unfold out,WindowWorld.out,WindowWorld.base,wrap. cbn [vlevel_eval].
  unfold vlevel_imax_nat. destruct (val xs (outside h k));lia.
Qed.

Lemma pays_axis h k i t : i<h+k -> t<=val (spike i t) (out h k).
Proof.
  intro small. set (x:=spike i t).
  assert (price : nth i x 0=t) by (unfold x;now rewrite slot,Nat.eqb_refl).
  destruct (lt_dec i h) as [marker|other].
  - pose proof (@peak_lower h x i marker). pose proof (GuardDrop.covers h x).
    unfold out. cbn [vlevel_eval]. lia.
  - destruct t as [|t];[lia|].
    assert (on : 0<val x (outside h k)).
    { pose proof (@outer_lower h k x (i-h) ltac:(lia)) as cost.
      replace (h+(i-h)) with i in cost by lia. lia. }
    pose proof (@pays h k x on).
    pose proof (@peak_lower (width h k) x i ltac:(unfold width;lia)). lia.
Qed.

Lemma pays_line h k j t : t<=val (line h k j t) (out h k).
Proof.
  destruct (lt_dec j k) as [lt|ge].
  - set (x:=line h k j t).
    assert (on : 0<val x (outside h k)).
    { pose proof (@outer_lower h k x j lt) as a. unfold x in a. rewrite side,Nat.eqb_refl in a by assumption. exact a. }
    pose proof (@pays h k x on) as hi.
    pose proof (@peak_lower (width h k) x (h+k) ltac:(unfold width;lia)) as p.
    unfold x in p. rewrite endpt in p. exact (Nat.le_trans _ _ _ p hi).
  - unfold line. rewrite (proj2 (Nat.ltb_ge j k) ltac:(lia)).
    exact (proj2 (@GuardRay.escape h k VLZero t (Nat.le_0_l _))).
Qed.

(** A gap must use an individual coordinate higher than the
    payment. With a missing marker the quiet signal cannot pay. *)
Lemma upper d u xs m : vlevel_wf d u ->
  (forall i, i<d -> nth i xs 0<=m) -> val xs u<=m+depth u.
Proof.
  intros wf le. induction u as [|u ih|a ih b jh|a ih b jh|i];
    cbn [vlevel_wf vlevel_eval depth] in *.
  - lia.
  - specialize (ih wf). lia.
  - specialize (ih (proj1 wf)). specialize (jh (proj2 wf)). lia.
  - specialize (ih (proj1 wf)). specialize (jh (proj2 wf)).
    unfold vlevel_imax_nat. destruct (val xs b);lia.
  - specialize (le i wf). lia.
Qed.

Lemma partial_price h k xs : code h xs<>repeat true h -> val xs (outside h k)=0 ->
  val xs (out h k)<=Nat.max (S (width h k)) (val xs (reference h)).
Proof.
  intros miss off.
  pose proof (proj2 (SupportWeight.signal h xs (strat_numeral (S (S (width h k))))) miss).
  pose proof (proj2 (SupportWeight.signal h xs (VLParam (h+k))) miss).
  pose proof (GuardDrop.covers h xs).
  unfold out,WindowWorld.out,WindowWorld.base,wrap,floor. cbn [vlevel_eval].
  rewrite strat_numeral_eval,off. cbn [vlevel_imax_nat]. lia.
Qed.

Lemma needs h k u xs :
  gap u (out h k) xs ->
  (forall i, i<h+k -> nth i xs 0<=val xs u) ->
  val xs u<nth (h+k) xs 0 /\
  (code h xs=repeat true h \/ 0<val xs (outside h k)).
Proof.
  intros diff small. unfold gap in diff. split.
  - destruct (le_dec (nth (h+k) xs 0) (val xs u)) as [no|gt];[|lia].
    exfalso. revert diff. apply Nat.le_ngt.
    apply (@upper (width h k));[exact (proj2 (proj2 (proj2 (MarkerWorld.formed_all h k [] 0))))|].
    unfold width. intros i lt. destruct (Nat.eq_dec i (h+k)) as [->|neq];[exact no|apply small;lia].
  - destruct (list_eq_dec Bool.bool_dec (code h xs) (repeat true h)) as [all|missing];[now left|].
    right. destruct (Nat.eq_dec (val xs (outside h k)) 0) as [off|pos];[|lia].
    pose proof (@partial_price h k xs missing off).
    pose proof (@upper h (reference h) xs (val xs u)
      (proj1 (WindowLower.prices h [] 0)) ltac:(intros;apply small;lia)).
    assert (lo : S (width h k)<=depth (out h k)).
    { assert (n : forall d, depth (strat_numeral d)=d) by (intro d;induction d;cbn;congruence).
      unfold out,WindowWorld.out. cbn [depth]. rewrite n. lia. }
    assert (hi : depth (reference h)<=depth (out h k)) by apply Nat.le_max_r.
    lia.
Qed.

Lemma positive h k xs : 0<val xs (outside h k) ->
  exists j,j<k /\ 0<nth (h+j) xs 0.
Proof.
  induction k as [|k ih];intro pos;[exact (False_rect _ (Nat.lt_irrefl _ pos))|].
  cbn [outside vlevel_eval] in pos.
  destruct (Nat.eq_dec (nth (h+k) xs 0) 0) as [zero|nz].
  - destruct (ih ltac:(lia)) as [j [lt hit]]. exists j. split;lia.
  - exists k. split;lia.
Qed.

Lemma shrink h k j u xs :
  val xs u<nth (h+k) xs 0 ->
  (forall i, nth i (line h k j (nth (h+k) xs 0)) 0<=nth i xs 0) ->
  route h k j u.
Proof.
  intros hi le. apply constant.
  apply (@local h k j u (nth (h+k) xs 0)).
  exact (Nat.le_lt_trans _ _ _ (@GuardLimit.monotone u _ _ le) hi).
Qed.

Lemma to_side h k u xs j : val xs u<nth (h+k) xs 0 ->
  j<k -> 0<nth (h+j) xs 0 -> route h k j u.
Proof.
  intros hi lt pos. apply (@shrink h k j u xs hi).
  intro i. rewrite side by exact lt.
  destruct (Nat.eqb_spec i (h+j)),(Nat.eqb_spec i (h+k));subst;lia.
Qed.

Lemma to_top h k u xs : val xs u<nth (h+k) xs 0 ->
  code h xs=repeat true h -> route h k k u.
Proof.
  intros hi full. apply (@shrink h k k u xs hi).
  intro i. rewrite last,GuardSignal.blocks.
  destruct (Nat.ltb_spec i h) as [lt|ge].
  - now apply (proj1 (GuardLimit.full _ _) full).
  - destruct (Nat.eqb_spec i (h+k));subst;lia.
Qed.

Definition high h k m := S (m+depth (out h k)).

Lemma axis_gap h k u i : i<h+k -> val (axis i) u=0 ->
  gap u (out h k) (spike i (high h k 0)).
Proof.
  intros small zero. pose proof (@pays_axis h k i (high h k 0) small).
  pose proof (proj1 (@axis_test u i (high h k 0) (Nat.lt_0_succ _)) zero).
  unfold gap,high in *. lia.
Qed.

Lemma line_gap h k u j : route h k j u ->
  gap u (out h k) (line h k j (high h k (val (line h k j 0) u))).
Proof.
  intro free. pose proof (proj1 (constant _ _ _ _) free) as cost.
  pose proof (pays_line h k j (high h k (val (line h k j 0) u))).
  unfold gap. rewrite cost. unfold high in *. lia.
Qed.

Definition axes h k u := exists i,i<h+k /\ val (axis i) u=0.
Definition routes h k u := exists j,j<=k /\ route h k j u.

Theorem test_gap h k u : val [] u=0 ->
  ((exists xs, gap u (out h k) xs) <-> axes h k u \/ routes h k u).
Proof.
  intro origin. split.
  - intros [xs diff].
    destruct (find (fun i=>val (axis i) u=?0) (seq 0 (h+k))) as [i|] eqn:e.
    + apply find_some in e as [mem hit]. apply in_seq in mem. apply Nat.eqb_eq in hit.
      left. exists i. split;lia.
    + right. assert (small : forall i, i<h+k -> nth i xs 0<=val xs u).
      { intros i lt. apply (proj1 (@obligate u i origin)).
        pose proof (find_none _ _ e i ltac:(apply in_seq;lia)) as hit. apply Nat.eqb_neq in hit. lia. }
      destruct (@needs h k u xs diff small) as [hi [full|on]].
      * exists k. split;[lia|exact (@to_top h k u xs hi full)].
      * destruct (@positive h k xs on) as [j [lt pos]].
        exists j. split;[lia|exact (@to_side h k u xs j hi lt pos)].
  - intros [[i [lt zero]]|[j [_ free]]].
    + eexists. exact (@axis_gap h k u i lt zero).
    + eexists. exact (@line_gap h k u j free).
Qed.

Theorem exact h k u : vlevel_wf (width h k) u -> val [] u=0 ->
  (escapes (fun _=>u) [(nameF,out h k)] <-> axes h k u \/ routes h k u).
Proof.
  intros _ zero. rewrite <-(@test_gap h k u zero).
  split.
  - intros (n & v & xs & [eq|[]] & diff). injection eq as <- <-. now exists xs.
  - intros [xs diff]. exists nameF,(out h k),xs. now split;[left|].
Qed.

Print Assumptions slot.
Print Assumptions side.
Print Assumptions endpt.
Print Assumptions side_base.
Print Assumptions top_base.
Print Assumptions local.
Print Assumptions constant.
Print Assumptions ray_test.
Print Assumptions axis_test.
Print Assumptions obligate.
Print Assumptions pays_axis.
Print Assumptions pays_line.
Print Assumptions partial_price.
Print Assumptions needs.
Print Assumptions positive.
Print Assumptions to_side.
Print Assumptions to_top.
Print Assumptions axis_gap.
Print Assumptions line_gap.
Print Assumptions test_gap.
Print Assumptions exact.
