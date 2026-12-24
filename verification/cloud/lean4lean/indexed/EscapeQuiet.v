(** With a conditional signal, every route needs a high, exclusive
    observation. Locking prices also forces one low full-marker row.
    Only markers that do not themselves open a route need their own
    singleton observations. *)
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

From Joint Require Import SignalRoute SignalRouteBoard SignalRoutePay SignalRouteGame.
From Joint Require SignalRouteTest SignalRouteFast.

From Joint Require Import SignalRouteLower EscapeLock.

From Joint Require Import EscapePrice.

From Joint Require Import EscapeRow.

From Joint Require Import EscapePack.


Definition exclusive h k p j xs :=
  active h k xs=true /\ val xs (toll h k p)<nth (h+k) xs 0 /\
  forall r,r<=k -> live h k xs r=true -> r=j.

Lemma lit h k p j xs : exclusive h k p j xs -> live h k xs j=true.
Proof.
  intros [on [_ only]]. unfold active in on.
  apply existsb_exists in on as [r [mem yes]]. apply all_ids in mem.
  now rewrite <-(only r mem yes).
Qed.

Lemma conditional_ok h k p : 0<h -> valid_zero h k (quiet h k p).
Proof.
  intro pos. split.
  - split;[exact (vlevel_wf_mono _ (Nat.le_succ_diag_r _) (toll_wf h k p))|].
    apply SignalRouteBoard.scoped,SignalRouteBoard.ok.
  - rewrite amount,off by assumption. apply toll_zero;[assumption|apply origin_empty].
Qed.

Lemma force_route h k n (a:machine n) p j : 0<h -> solves h k a -> j<=k ->
  exists xs, In xs (transcript a (quiet h k p)) /\ exclusive h k p j xs.
Proof.
  intros pos ok le.
  pose proof (@negative h k n a p _ pos ok (@conditional_ok h k p pos) (fun _=>le_n _)) as no.
  set (alt:=VLMax (toll h k p) (erase h k 0 j)).
  assert (sc:vlevel_wf (width h k) alt).
  { split;[exact (vlevel_wf_mono _ (Nat.le_succ_diag_r _) (toll_wf h k p))|].
    apply SignalRouteBoard.scoped,ok_rest. }
  assert (orig:val [] alt=0).
  { unfold alt,erase. cbn [vlevel_eval].
    rewrite (@toll_zero h k p [] pos (@origin_empty _)),SignalRouteGame.zero;
      [reflexivity|assumption|apply ok_rest]. }
  assert (yes:run a alt=true).
  { apply (ok _ sc orig),(@SignalRoute.exact h k _ sc orig). right. exists j. split;[lia|].
    apply constant. intro t. unfold alt. cbn [vlevel_eval]. f_equal.
    - apply (@SharedLevel.same_eval (h+k));[intros;apply SignalRoute.fixed;lia|apply toll_wf].
    - exact (proj1 (constant _ _ _ _) (@give h k 0 j pos le) t). }
  destruct (@HiddenCount.separate n a (quiet h k p) alt ltac:(congruence)) as [xs [mem diff]].
  exists xs. split;[assumption|]. unfold alt,quiet in diff. cbn [vlevel_eval] in diff.
  destruct (@unseen h k 0 j xs ltac:(intro e;rewrite e in diff;contradiction)) as [on [_ only]].
  split;[assumption|]. split;[|assumption].
  pose proof (toll_peak h k p xs). rewrite paid,on in diff. unfold erase in diff.
  rewrite price in diff by apply ok_rest. destruct (existsb (live h k xs) (clear k j)),
    (existsb (live h k xs) (ids k));lia.
Qed.

Definition low h k p xs := live h k xs k=true /\ nth (h+k) xs 0<=val xs (toll h k p).
Definition tag h k p m i xs :=
  if i <? m then single (h+k) i xs else
  if i =? S (m+k) then low h k p xs else exclusive h k p (i-m) xs.

Definition allowed_count h m := m<=h /\ (0<m -> 1<h).

Lemma active_tag h k p m i xs : m<=i -> tag h k p m i xs -> active h k xs=true.
Proof.
  unfold tag. destruct (Nat.ltb_spec i m);[lia|].
  destruct (i =? S (m+k));intros _ [on _];[apply (@choose h k _ k (le_n k))|];assumption.
Qed.

Lemma tag_apart h k p m : allowed_count h m -> apart (m+k+2) (tag h k p m).
Proof.
  intros [le many] i j xs il jl a b.
  destruct (lt_dec i m) as [lt|ge],(lt_dec j m) as [jt|jg];try apply Nat.nlt_ge in ge;try apply Nat.nlt_ge in jg.
  - unfold tag in a,b. rewrite (proj2 (Nat.ltb_lt _ _) lt) in a.
    rewrite (proj2 (Nat.ltb_lt _ _) jt) in b. exact (@one _ j xs i b ltac:(lia) (proj1 a)).
  - unfold tag in a. rewrite (proj2 (Nat.ltb_lt _ _) lt) in a.
    pose proof (@solitary h k xs i ltac:(apply many;lia) ltac:(lia) (proj2 a)).
    pose proof (active_tag jg b). congruence.
  - unfold tag in b. rewrite (proj2 (Nat.ltb_lt _ _) jt) in b.
    pose proof (@solitary h k xs j ltac:(apply many;lia) ltac:(lia) (proj2 b)).
    pose proof (active_tag ge a). congruence.
  - unfold tag in a,b. rewrite (proj2 (Nat.ltb_ge _ _) ge) in a.
    rewrite (proj2 (Nat.ltb_ge _ _) jg) in b.
    destruct (Nat.eqb_spec i (S (m+k))),(Nat.eqb_spec j (S (m+k)));[lia| | |].
    + destruct a as [_ lo],b as [_ [hi _]]. lia.
    + destruct b as [_ lo],a as [_ [hi _]]. lia.
    + pose proof (lit a). destruct b as [_ [_ only]].
      specialize (only (i-m) ltac:(lia) H). lia.
Qed.

Definition locked h k n (a:machine n) p := forall j qs ys,
  prefix qs (transcript a (quiet h k p)) -> In ys qs -> fire h k j ys=true ->
  exists xs, In xs qs /\ fire h k j xs=true /\ nth (h+k) xs 0<=p j.

Lemma acquire h k n (a:machine n) : exists p,locked h k a p.
Proof.
  destruct (@lock (fire h k) (fun x=>nth (h+k) x 0) (quiet h k)
    (@local_price h k) n a (fun _=>false) (fun _=>0)) as (p & _ & good).
  exists p. intros j qs ys pre mem on. exact (good j eq_refl qs pre ys mem on).
Qed.

Theorem quiet_cover h k n (a:machine n) p m :
  0<h -> allowed_count h m -> solves h k a -> locked h k a p ->
  covers (m+k+2) (tag h k p m) (transcript a (quiet h k p)).
Proof.
  intros pos [le many] ok fixed i il. unfold tag. destruct (Nat.ltb_spec i m).
  - assert (hi:1<h) by (apply many;lia).
    apply (@force_single h k n a);[assumption|now apply quiet_ok|now apply quiet_no|lia| | |].
    + unfold width;lia.
    + intros;now apply quiet_empty.
    + intro xs. pose proof (proj1 (WinnerPeak.bounds (h+k) i xs)).
      pose proof (toll_peak h k p xs). unfold quiet. cbn [vlevel_eval]. lia.
  - destruct (Nat.eqb_spec i (S (m+k))).
    + destruct (@force_route h k n a p k pos ok (le_n _)) as [y [mem hit]].
      assert (on:fire h k h y=true) by (unfold fire;rewrite Nat.eqb_refl;exact (lit hit)).
      destruct (fixed h _ y ltac:(exists [];now rewrite app_nil_r) mem on)
        as (x & memx & full & small).
      exists x. split;[assumption|]. pose proof (@covered h k p x h (le_n _) full).
      unfold fire in full. rewrite Nat.eqb_refl in full. split;[assumption|lia].
    + apply (@force_route h k n a);auto;lia.
Qed.

Print Assumptions lit.
Print Assumptions conditional_ok.
Print Assumptions force_route.
Print Assumptions tag_apart.
Print Assumptions acquire.
Print Assumptions quiet_cover.
