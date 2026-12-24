(** Fixed sequences of right comb questions are strictly weaker.
    A single query separates at most one adjacent pair of test headers. *)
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
From Joint Require Import SyncFilter SyncDetect ShapeBase DLeafBase DExecLevel.

From Joint Require DLeafSub DExecLevel ShapeCompare DExecFrontSort DExecFrontExpect DLeafDecl.
From Joint Require DExecTarget DExecPre.
From Joint Require Import DExecAlphaBase DExecInfer.
From Joint Require DExecRaw DExecSubmit.
From Joint Require Import PrefixMatchRead PrefixMatch PrefixMatchAlias PureMoreTrace
  MotiveDeclHistory DLeafHistory DExecSubmit DExecPublic.
From Joint Require DLeafExact DExecRun DExecAlphaRange.
From Joint Require DExecCross DLeafApart DExecBridge DLeafHistoryApart GateAdmit.
From Joint Require Import DExecMixed DLeafHistoryApart.


From Joint Require Import DExecMixAdmit DExecSpectrum DExecAlphaSharp.
From Joint Require DExecCell.

From Joint Require Import DExecLeft DExecRight.
From Joint Require ShapeAlphaTwins.
From Joint Require Import DExecSearch.

Definition responses (qs:list question) t := map (fun q => run q t) qs.

Definition hit q p := limit q p <= fuel q /\ fuel q < limit q (S p).

Lemma unique q p r : hit q p -> hit q r -> p = r.
Proof.
  unfold hit. intros [a b] [c d].
  destruct (Nat.lt_trichotomy p r) as [low|[eq|high]];[|assumption|].
  - pose proof (@growing q (S p) r low). lia.
  - pose proof (@growing q (S r) p high). lia.
Qed.

Lemma split_at qs p :
  responses qs (pack p) <> responses qs (pack (S p)) ->
  exists q, In q qs /\ hit q p.
Proof.
  unfold responses. induction qs as [|q qs ih];[intro h;exfalso;apply h;reflexivity|].
  intro ne. destruct (le_dec (limit q p) (fuel q)),(le_dec (limit q (S p)) (fuel q)).
  all: try (exists q;split;[now left|unfold hit;lia]).
  all: assert (e : run q (pack p) = run q (pack (S p)))
    by (rewrite !binary;destruct (Nat.leb_spec (limit q p) (fuel q)),
      (Nat.leb_spec (limit q (S p)) (fuel q));pose proof (@growing q p (S p) ltac:(lia));try lia;reflexivity).
  all: cbn [map] in ne;rewrite e in ne;destruct (ih ltac:(congruence)) as [r [mem a]];
    exists r;split;[now right|exact a].
Qed.

Lemma many ps qs :
  NoDup ps -> (forall p, In p ps -> exists q, In q qs /\ hit q p) ->
  length ps <= length qs.
Proof.
  revert qs. induction ps as [|p ps ih];intros qs nd tests;[apply Nat.le_0_l|].
  inversion nd as [|? ? absent free];subst.
  destruct (tests p (or_introl eq_refl)) as [q [in_q h]].
  apply in_split in in_q as (a & b & ->).
  assert (rest : length ps <= length (a ++ b)).
  { apply ih;[assumption|]. intros r mem.
    destruct (tests r (or_intror mem)) as [x [xm hit_x]]. exists x.
    split;[|assumption]. apply in_app_iff in xm. apply in_app_iff.
    destruct xm as [l|[<-|right]];auto.
    apply unique with (r:=r) in h;[subst;contradiction|assumption]. }
  rewrite length_app in *. cbn [length]. lia.
Qed.

Definition solves_fixed k (qs:list question) :=
  exists decode:list (result environment) -> nat,
    forall t, prefix t < k -> decode (responses qs t) = prefix t.

Lemma lower k qs : solves_fixed k qs -> k-1 <= length qs.
Proof.
  intros [read good]. rewrite <- (length_seq (k-1) 0).
  apply many;[apply seq_NoDup|]. intros p valid. apply in_seq in valid.
  apply split_at. intro eq. apply (f_equal read) in eq.
  rewrite !good,!(proj1 (dimensions _)) in eq;try rewrite (proj1 (dimensions _));lia.
Qed.

Fixpoint all_cuts n :=
  match n with 0 => [] | S m => cut m :: all_cuts m end.

Definition count answers :=
  length (filter (fun x:result environment =>
    match x with Decline OutOfFuel => true | _ => false end) answers).

Lemma fixed n t : count (responses (all_cuts n) t) = Nat.min n (prefix t).
Proof.
  induction n as [|n ih];[reflexivity|].
  unfold count,responses in *. cbn [all_cuts map filter]. rewrite above.
  destruct (Nat.ltb_spec n (prefix t));cbn [filter length];rewrite ih;lia.
Qed.

Theorem optimum k m :
  (exists qs, length qs = m /\ solves_fixed k qs) <-> k-1 <= m.
Proof.
  split.
  - intros [qs [<- ok]]. now apply lower.
  - intro le. exists (all_cuts m). split.
    + clear le. induction m;cbn [all_cuts length];lia.
    + exists count. intros t bound. rewrite fixed. lia.
Qed.

Theorem gap d :
  (exists s:strategy d, solves (2^d) s) /\
  (forall m, (exists qs, length qs = m /\ solves_fixed (2^d) qs) <-> 2^d-1 <= m).
Proof. split;[apply DExecSearch.optimum;lia|intro;apply optimum]. Qed.

Print Assumptions unique.
Print Assumptions split_at.
Print Assumptions many.
Print Assumptions lower.
Print Assumptions fixed.
Print Assumptions optimum.
Print Assumptions gap.
