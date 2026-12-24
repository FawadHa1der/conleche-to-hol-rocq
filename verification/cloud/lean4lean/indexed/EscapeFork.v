(** Fork the execution at a disagreement. On the quiet branch every
    row is essential if the observer saves the putative last query.
    On the loud branch the shared prefix already spends two extras. *)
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

From Joint Require Import EscapeQuiet EscapeLoud.


Lemma outside_spare h k p m xs : 0<h -> 0<k -> m<=h -> single (S (h+k)) h xs ->
  spare (m+k+2) (tag h k p m) xs.
Proof.
  intros pos out le sx i il. unfold tag.
  destruct (Nat.ltb_spec i m);intro hit.
  - pose proof (@one _ _ _ i sx ltac:(lia) (proj1 hit)). lia.
  - destruct (i=?S (m+k)).
    + destruct hit as [full _]. apply opened in full.
      pose proof (proj1 (GuardLimit.full _ _) full 0 pos) as on.
      pose proof (@one _ _ _ 0 sx ltac:(lia) on). lia.
    + destruct hit as [_ [hi _]].
      pose proof (@one _ _ _ (h+k) sx ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma again h k n (a:machine n) p qs y i :
  locked h k a p -> prefix qs (transcript a (quiet h k p)) ->
  In y qs -> i<h -> 0<nth i y 0 ->
  exists x,In x qs /\ 0<nth i x 0 /\ nth (h+k) x 0<=val x (toll h k p).
Proof.
  intros fixed pre mem lt yes.
  assert (on:forall z,fire h k i z=true <-> 0<nth i z 0).
  { intro z. unfold fire. destruct (Nat.eqb_spec i h);[lia|apply Nat.ltb_lt]. }
  destruct (fixed i qs y pre mem (proj2 (on _) yes)) as (x & m & lit & lo).
  pose proof (@covered h k p x i ltac:(lia) lit). exists x. split;[assumption|].
  split;[now apply on|lia].
Qed.

Theorem lower h k m n (a:machine n) :
  0<h -> 0<k -> allowed_count h m -> solves h k a -> m+k+3<=n.
Proof.
  intros pos out ample ok.
  destruct (le_dec (m+k+3) n);[assumption|exfalso].
  destruct (@acquire h k n a) as [p fixed].
  pose proof (@quiet_cover h k n a p m pos ample ok fixed) as hit.
  pose proof (@tag_apart h k p m ample) as dis.
  assert (size:length (transcript a (quiet h k p))<=m+k+2)
    by (rewrite HiddenCount.size;lia).
  destruct ample as [le many].
  destruct (@fork n a (quiet h k p) (loud h k p)) as [same|(qs & y & left & right & mem & diff)].
  - destruct (@loud_axis h k n a p h pos ok ltac:(lia)) as (x & mx & sx).
    rewrite <-same in mx. apply (@tight _ _ _ x dis hit size mx).
    intros i il use. exfalso. exact (@outside_spare h k p m x pos out le sx i il use).
  - rewrite amount in diff. destruct (active h k y) eqn:inactive;[contradiction|].
    unfold loud in diff. cbn [vlevel_eval] in diff.
    assert (hi:val y (toll h k p)<nth (h+k) y 0) by lia.
    apply (@tight _ _ _ y dis hit size (inside left mem)).
    intros i il use. destruct (lt_dec i m) as [lt|ge].
    + unfold tag in use. rewrite (proj2 (Nat.ltb_lt _ _) lt) in use.
      destruct (@again h k n a p qs y i fixed left mem ltac:(lia) (proj1 use))
        as (x & mx & on & lo).
      destruct (Nat.eq_dec (val x (other (h+k) i)) 0) as [alone|other_on].
      * exists x. split;[exact (inside left mx)|]. split;[intro e;subst;lia|].
        unfold tag. rewrite (proj2 (Nat.ltb_lt _ _) lt). now split.
      * exfalso. assert (more:h+k+3<=n).
        { apply (@loud_cost h k n a p x y i out ok ltac:(lia)
            (inside right mx) (inside right mem) on);[intros [_ bad];contradiction|assumption|lia]. }
        lia.
    + pose proof (@active_tag h k p m i y ltac:(lia) use). congruence.
Qed.

Theorem many_markers h k : 1<h -> 0<k ->
  (forall n (a:machine n),solves h k a -> h+k+3<=n) /\
  exists a:machine (h+k+3),solves h k a.
Proof.
  intros many outside. split.
  - intros n a. apply (@lower h k h);[lia|lia|split;lia].
  - exact (SignalRouteFast.cost h k).
Qed.

Print Assumptions outside_spare.
Print Assumptions again.
Print Assumptions lower.
Print Assumptions many_markers.
