(** Enumerate all programs obtained by flipping index answers. Even at
    public threshold three there can be exponentially many distinct raw
    expressions with exactly one typable expression in this family. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory Inductive InjectivityPreservation.
From Joint Require Import Singleton ExecutableIota CallReader ArrowReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream GenericRank LimitDecl LimitHistory LimitDependent
  LimitGate LimitTelescope TwinTyped TwinHead TwinStep TwinCore BodyChecks
  Arrows WeakHead LabelledProgram ReadSubBeta JointPatterns JointNormal JointRest
  SwitchKey SwitchTree SwitchImage SwitchTyping DecisionPaint DecisionCost
  DecisionTree DecisionActive DecisionTrace.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import NestedCore JointRoute DecisionTyping DecisionIndex.
From Joint Require Import SyncTyping.
From Joint Require Import JointPublic.
From Joint Require Reopen DecisionCanonical DecisionRigid.
From Joint Require Import Gates GatesTrace GatesActive GatesTyping GatesExact.
From Joint Require Import DecisionChurch SyncSample.
From Joint Require SyncChoice.
From Joint Require Import GatesMask GatesMaskTyping.

Definition put (b:bool) (m:nat -> bool) n := match n with 0 => b | S i => m i end.
Fixpoint masks n :=
  match n with
  | 0 => [clean]
  | S k => map (put false) (masks k) ++ map (put true) (masks k)
  end.

Lemma count n : length (masks n) = 2 ^ n.
Proof.
  induction n as [|n ih];[reflexivity|].
  cbn [masks]. rewrite length_app,!length_map,ih. cbn [Nat.pow]. lia.
Qed.

Lemma covers n : forall m, exists w, In w (masks n) /\ agree w m 0 n.
Proof.
  induction n as [|n ih];intro m.
  - exists clean. split;[now left|unfold agree;intros;lia].
  - destruct (ih (fun i => m (S i))) as (w & inside & eq).
    exists (put (m 0) w). split.
    + cbn [masks]. apply in_or_app. destruct (m 0);[right|left];now apply in_map.
    + intros [|i] range;[reflexivity|]. apply eq. lia.
Qed.

Lemma separate n : forall f:(nat -> bool) -> expr,
  (forall m w, f m = f w -> agree m w 0 n) -> NoDup (map f (masks n)).
Proof.
  induction n as [|n ih];intros f sep.
  - constructor;[intro h;inversion h|constructor].
  - cbn [masks]. rewrite map_app,!map_map. apply NoDup_app.
    + apply ih. intros m w same i le. exact (sep _ _ same (S i) ltac:(lia)).
    + apply ih. intros m w same i le. exact (sep _ _ same (S i) ltac:(lia)).
    + intros e hit miss. apply in_map_iff in hit,miss.
      destruct hit as (m & <- & _),miss as (w & eq & _).
      discriminate (sep _ _ eq 0 ltac:(lia)).
Qed.

Definition family a := map (fun m => program m 0 a) (masks (size a)).
Lemma cardinality a : NoDup (family a) /\ length (family a) = 2 ^ size a.
Proof.
  split.
  - apply separate. intros m w same. exact (proj1 (distinct m w a 0) same).
  - unfold family. now rewrite length_map,count.
Qed.

Lemma member a e : In e (family a) <-> exists m, program m 0 a = e.
Proof.
  unfold family. rewrite in_map_iff. split.
  - intros (m & eq & _). now exists m.
  - intros [m <-]. destruct (covers (size a) m) as (w & inside & same).
    exists w. split;[now apply distinct|assumption].
Qed.

Section Certificate.
Context {tr:list VDecl} {E:VEnv} (formed:chunks ds) (state:certified ds tr E).

Theorem spectrum a e : In e (family a) ->
  (forall f, whnf f ds [] empty_context e = timed (cost a) f (SyncChoice.output (result a))) /\
  exists X, read [] 0 e = Some X /\
    (VExprWF E 0 [] X <-> e = program clean 0 a) /\
    VWHRedS E 0 (rules ds) [] X (SyncChoice.view (result a)) /\
    VWHNF E 0 (rules ds) [] (SyncChoice.view (result a)).
Proof.
  rewrite member. intros (m & <-). split;[apply GatesMask.public|].
  destruct (GatesMask.reading m 0 a) as [X rx]. exists X. split;[exact rx|].
  split;[exact (GatesMaskTyping.unique formed state rx)|].
  exact (GatesMask.active E 0 [] rx).
Qed.

Fixpoint hidden n :=
  match n with
  | 0 => returner false
  | S k => fork k 0 true (returner true) (hidden k)
  end.

Theorem fixed n :
  let a := hidden (S n) in
  NoDup (family a) /\ length (family a) = 2 ^ (S n) /\
  In (program clean 0 a) (family a) /\
  forall e, In e (family a) ->
    (forall f, whnf f ds [] empty_context e = timed 3 f (SyncChoice.output true)) /\
    exists X, read [] 0 e = Some X /\
      (VExprWF E 0 [] X <-> e = program clean 0 a) /\
      VWHRedS E 0 (rules ds) [] X (SyncChoice.view true) /\
      VWHNF E 0 (rules ds) [] (SyncChoice.view true).
Proof.
  intro a. assert (sz : forall j, size (hidden j) = j).
  { induction j as [|j ih];[reflexivity|]. cbn [hidden size]. now rewrite ih. }
  destruct (cardinality a) as [nd count]. split;[exact nd|].
  split;[rewrite count;unfold a;now rewrite sz|].
  split;[apply member;now exists clean|]. intros e mem. exact (spectrum mem).
Qed.
End Certificate.

Print Assumptions count.
Print Assumptions covers.
Print Assumptions separate.
Print Assumptions cardinality.
Print Assumptions member.
Print Assumptions spectrum.
Print Assumptions fixed.
