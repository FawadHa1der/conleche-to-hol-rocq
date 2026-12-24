(** Stop the ordinary path with one fewer query than there are
    suffix bits. No whole protected family can remain untouched. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations Inductive
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import Singleton ExecutableIota CallReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream LimitDecl LimitGate TwinStep BodyChecks
  NestedCore IotaRun SwitchKey DecisionChurch SyncTyping SyncSample SyncChoice.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require CrossBase ArrowReader DecisionCost.
From Joint Require Import SyncFilter SyncDetect ShapeBase.

From Joint Require ShapeSub ShapeLevel ShapeCompare ShapeFrontSort ShapeFrontExpect ShapeDecl.
From Joint Require ShapeTarget ShapePre.
From Joint Require Import ShapeAlphaBase ShapeInfer.
From Joint Require ShapeRaw ShapeSubmit.
From Joint Require Import PrefixMatchRead PrefixMatch PrefixMatchAlias PureMoreTrace
  MotiveDeclHistory ShapeHistory ShapeSubmit ShapePublic.
From Joint Require ShapeDeclExact ShapeRun ShapeAlphaRange.
From Joint Require ShapeCross ShapeDeclApart ShapeBridge ShapeHistoryApart GateAdmit.
From Joint Require Import ShapeMixed ShapeHistoryApart.
From Joint Require ShapeHistoryWords ShapeAlphaTwins.
From Joint Require Import ShapeMixAdmit ShapeHistoryWords.
From Joint Require Import ShapeAuditPath.

From Joint Require Import ShapeAudit.
From Joint Require Import ShapePad.
From Joint Require Import ShapePadBound.
From Joint Require ShapeTwo.

From Joint Require ShapePadGame.
From Joint Require Import GroupTrace.
From Joint Require GroupLower GroupUpper GroupProbe PairMask PairTrace PairUpper.
From Joint Require Import GroupBinary.
From Joint Require Import GroupUniform.
From Joint Require Import GroupPartition.
From Joint Require GroupOptimum GroupBatch.
From Joint Require GroupSixUpper.
From Joint Require Import SpillGuard.

Lemma outside_range p k s m q (t:strategy m) : s+p=23 -> q<=m ->
  exists classes outs, length classes=m-q /\ length outs=2^q /\
    forall w xs, length w=k+5 -> length xs=s -> ~In (label k w) classes ->
    In (execute p t (protect w xs)) outs.
Proof.
  intro pad. induction t as [x|m style u d f next ih];intro le.
  - assert (q=0) by lia. subst q. exists [],[x]. cbn. auto.
  - destruct (Nat.eq_dec q (S m)) as [->|less].
    + destruct (GroupBinary.capacity p (k+6+s) (ask style u d f next)) as [ws [len out]].
      exists [],ws. split;[cbn [length];lia|]. split;[exact len|].
      intros w xs lw lx _. apply out. unfold protect. rewrite length_app. cbn [length]. lia.
    + destruct (ih (ShapePadGame.ordinary p (k+6+s) style u d f) ltac:(lia))
        as [cs [ws [l [len out]]]].
      exists (label k (guess (k+5) u)::cs),ws.
      split;[cbn [length];lia|]. split;[exact len|].
      intros w xs lw lx unseen. cbn [execute].
      rewrite (@SpillGuard.masked p k w xs style u d f lw ltac:(lia) ltac:(intro;apply unseen;now left)).
      replace (length (protect w xs)) with (k+6+s) by
        (unfold protect;rewrite length_app;cbn [length];lia).
      apply out;[assumption|assumption|intro bad;apply unseen;now right].
Qed.

Lemma capacity_cut p k s m q (t:strategy m) : s+p=23 -> q<s ->
  solves_at p (k+6+s) t -> 6*2^k <= m-q.
Proof.
  intros pad small ok. pose proof (GroupBinary.linear ok) as many.
  destruct (@outside_range p k s m q t pad ltac:(lia)) as [cs [outs [count0 [size out]]]].
  change ((4+2)*2^k<=m-q). rewrite <-GroupLower.size_levels,<-count0.
  apply NoDup_incl_length;[apply GroupLower.distinct|].
  intros lab mem. destruct (@GroupLower.preimage k 4 lab mem) as [w [len <-]].
  destruct (in_dec (list_eq_dec Bool.bool_dec) (label k w) cs) as [hit|no];[exact hit|].
  assert (fit : incl (map (protect w) (words s)) outs).
  { intros y sample. apply in_map_iff in sample as [xs [<- word]].
    apply ShapeHistoryWords.coverage in word.
    specialize (out w xs ltac:(lia) word no).
    rewrite ok in out by (unfold protect;rewrite length_app;cbn [length];lia).
    exact out. }
  assert (distinct : NoDup (map (protect w) (words s))).
  { apply ShapeHistoryWords.separate. intros a b eq. unfold protect in eq.
    apply app_inv_head in eq. now injection eq. }
  pose proof (NoDup_incl_length distinct fit) as le.
  rewrite length_map,ShapeHistoryWords.count,size in le.
  apply Nat.pow_le_mono_r_iff in le;lia.
Qed.

Theorem lower p k s m (t:strategy m) : s+p=23 ->
  solves_at p (k+6+s) t -> 6*2^k-1+s <= m.
Proof.
  intros pad ok. destruct s.
  - replace (k+6+0) with (k+29-p) in ok by lia.
    pose proof (@GroupOptimum.exponential p k m t ltac:(lia) ok). lia.
  - pose proof (@capacity_cut p k (S s) m s t pad ltac:(lia) ok).
    pose proof (GroupBinary.linear ok). lia.
Qed.

Corollary unpadded k m (t:strategy m) :
  solves_at 0 (k+29) t -> 6*2^k-1+23 <= m.
Proof.
  intro ok. apply (@lower 0 k 23 m t eq_refl).
  now replace (k+6+23) with (k+29) by lia.
Qed.

Print Assumptions outside_range.
Print Assumptions capacity_cut.
Print Assumptions lower.
Print Assumptions unpadded.
