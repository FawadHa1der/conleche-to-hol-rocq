From Stdlib Require Import List Arith Lia Bool NArith.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy WhnfPolicy
  SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows Universal WeakHead LabelledProgram CallReader ArrowReader
  ArrowMachine BottomWorld PrefixMatchAlias BottomView BottomSelf.
From Joint Require ReferenceWhnf BottomRawInfer ExecutableIota Reopen Scott.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require PolicyHead PolicyCore.
From Joint Require Import SpineInfer.

From Joint Require PolicyLocal.
Local Abbreviation go := PolicyLocal.step.

From Joint Require Import PolicyLink.

From Joint Require Import PolicyRounds.

From Joint Require Import PolicyImage.

From Joint Require Import PrefixMatchBridge MotiveDeclHistory.
From Joint Require SpineRun SpineAdmit SpineType BottomCheck PolicyTrace.

From Joint Require Import PolicyHistory.

From Joint Require Import PrefixMatchStream PolicyPublic.
From Joint Require PrefixMatchDelta BottomAdmit BottomNormal BottomProgram
  DLeafMachine DLeafRealize SafeBeta.

From Joint Require Import LinkedDelta.

From Joint Require LinkedBeta LinkedFold LinkedTrace.

From Joint Require Import SeedGraph.

From Joint Require Import SeedCost.

From Joint Require Import SeedStep.

From Joint Require Import SeedRounds.

From Joint Require Import SeedImage.
From Joint Require ReferenceInfer ReferencePublic.

From Joint Require Import SeedDelta.

From Joint Require Import SeedFold.

From Joint Require Import SeedTyped.
From Joint Require SeedCheck SeedInfer.

From Joint Require Import SeedTower SeedInstall.
From Joint Require SeedTowerType.

(** The same admitted table can erase every observation in one
    policy and reflect the entire closed halting problem in the other. *)
Section Family.
Variables (b:Arrows.tree) (m n:nat).
Let env:=table b m.
Definition supply t := chain (tower b m) (S n) t.

Lemma installed_program k t : Arrows.scoped k t -> linked env k (supply t).
Proof.
  intro sc. unfold supply. generalize (S n). intro j. induction j as [|j ih];[exact sc|].
  split;[apply available;lia|exact ih].
Qed.

Theorem trace mode ps g k t y : slots g k -> Arrows.scoped k t ->
  (returns mode env ps g (supply t) y <->
   S n*S m<whnf_round_limit mode /\ image (body t) y).
Proof.
  intros sg sc. rewrite (@SeedImage.exact mode env ps g k _ y sg (installed_program sc)).
  unfold within,supply. rewrite product. reflexivity.
Qed.

Variable colour:tm unit -> tm Arrows.tree.
Hypothesis erase:forall t, forget (colour t)=t.
Definition succeeds mode t := exists y,returns mode env [] empty_context (supply (colour t)) y.

Theorem observes mode t : Arrows.scoped 0 t ->
  (succeeds mode t <-> S n*S m<whnf_round_limit mode /\ wh_halts t).
Proof.
  intro sc. assert (sc':Arrows.scoped 0 (colour t)).
  { apply (proj1 (scoped_label (fun _=>tt) (colour t) 0)).
    change (Arrows.scoped 0 (forget (colour t))). now rewrite (erase t). }
  unfold succeeds. rewrite (@halts mode env [] empty_context 0 _ ltac:(intros j lt;lia)
    (installed_program sc')).
  unfold within,supply. rewrite product. cbn [stop steps converges]. now rewrite (erase t).
Qed.

Definition answers mode d := forall t, Arrows.scoped 0 t ->
  forall a c, Arrows.scoped 0 a -> Arrows.scoped 0 c ->
    (succeeds mode (app t (Scott.code t)) ->
      (succeeds mode (Scott.test d (Scott.code t) a c) <-> succeeds mode a)) /\
    (~succeeds mode (app t (Scott.code t)) ->
      (succeeds mode (Scott.test d (Scott.code t) a c) <-> succeeds mode c)).

Theorem classifier mode d : Arrows.scoped 0 d ->
  (answers mode d <-> whnf_round_limit mode<=S n*S m).
Proof.
  intro hd. assert (closed:forall t a c, Arrows.scoped 0 a -> Arrows.scoped 0 c ->
    Arrows.scoped 0 (Scott.test d (Scott.code t) a c))
    by (intros t a c ha hc; exact (conj (conj (conj hd (Scott.code_closed t)) ha) hc)).
  split.
  - intros h. apply Nat.nlt_ge. intro room. apply (Scott.no_decider hd).
    intros t ht a c ha hc. specialize (h t ht a c ha hc).
    rewrite (observes mode (t:=app t (Scott.code t)) (conj ht (Scott.code_closed t))),
      (observes mode (closed t a c ha hc)),(observes mode ha),(observes mode hc) in h.
    unfold Scott.K,Scott.diagonal. tauto.
  - intros miss t ht a c ha hc. rewrite (observes mode (closed t a c ha hc)),(observes mode ha),(observes mode hc).
    pose proof (proj1 (Nat.le_ngt _ _) miss). tauto.
Qed.
End Family.

Print Assumptions installed_program.
Print Assumptions trace.
Print Assumptions observes.
Print Assumptions classifier.
