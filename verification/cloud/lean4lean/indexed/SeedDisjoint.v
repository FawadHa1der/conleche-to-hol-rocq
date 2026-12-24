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

From Joint Require Import SeedTower.
From Joint Require SeedInstall SeedTowerType SeedSwitch PrefixMatch.

From Joint Require Import SeedMeter SeedUniform.
From Joint Require SeedBudget DLeafSimple.

From Joint Require SeedCover.

From Joint Require Import SeedInner.

(** A named entry whose expansion contains a call cannot occur
    in an operator chain. The latter ends at a lambda or is sealed. *)
Lemma bare env r : installed env r ->
  forall k z,linked env k z -> raw_term z=const (label r) -> inner z=None.
Proof.
  induction r as [a|e b j ih];intros inst k [t|n s T u|op x] hit eq;
    try discriminate;try (destruct t;discriminate);
    cbn [raw_term const] in eq;injection eq as ->;cbn [inner];
    destruct (ReferenceWhnf.opens s) eqn:open';try reflexivity.
  - pose proof (proj2 (SeedBudget.same (proj1 hit) (found_head inst)) open') as val.
    cbn [rhs] in val. unfold code in val. destruct (replacement a),u;try discriminate;reflexivity.
  - apply (ih (proj2 inst) _ _ (proj2 hit)).
    exact (proj2 (SeedBudget.same (proj1 hit) (found_head inst)) open').
Qed.

Lemma named_in n s T u : ReferenceWhnf.opens s=true ->
  map decl_name (expansion (named n s T u))=n::map decl_name (expansion u).
Proof. intro op. cbn [expansion]. rewrite op. destruct s;reflexivity. Qed.

Section History.
Variables (env:environment) (tr:list VDecl) (E:VEnv) (G:list Arrows.tree).
Hypotheses (parts:chunks env) (state:certified env tr E).
Let wf:=VEnvDeclsWF_to_VEnvWF (PrefixMatchBridge.history state).
Let inj:=safe state.
Let ok:=valid wf 0 G.
Let g:=telescope G.

Lemma follow n s T u k Y : linked env k (named n s T u) -> ReferenceWhnf.opens s=true ->
  VHasType E 0 g (view (named n s T u)) Y -> VHasType E 0 g (view u) Y.
Proof.
  intros hit op ty. pose proof (@delta env tr E G parts state n s T _ _
    (proj1 hit) op (reader (proj2 hit))) as red.
  exact (VIsDefEq_refl_r (VIsDefEq_trans_l wf inj ok ty red)).
Qed.

Lemma operand r : installed env r -> forall z k, linked env k z -> inner z=None ->
  VHasType E 0 g (view z) (A (dom (signature r))) ->
  forall n,In n (map decl_name (expansion z)) -> In n (SeedBudget.names r) -> False.
Proof.
  intros inst z. induction z as [t|m s T z ih|q z ih];intros k hit last ty n mem use.
  - contradiction.
  - destruct (ReferenceWhnf.opens s) eqn:op.
    + rewrite named_in in mem by assumption. destruct mem as [<-|later].
      * pose proof (proj1 (@SeedCover.member env tr E parts state r m s T _ inst (proj1 hit) use)) as hdr.
        pose proof (proj1 (@rigid E wf inj 0 _ (dom (signature r)) T ok)
          (VIsDefEq_uniqU wf inj ok ty (@constant env tr E G state _ _ _ _ (proj1 hit)))) as same.
        apply (@strict (dom (signature r)) (cod (signature r))). exact (eq_trans same hdr).
      * cbn [inner] in last. rewrite op in last.
        exact (ih _ (proj2 hit) last (@follow m s T z k _ hit op ty) n later use).
    + cbn [expansion] in mem. rewrite op in mem. contradiction.
  - cbn [inner] in last. destruct (inner z);discriminate.
Qed.
Theorem separate z r : forall k Y, linked env k z -> inner z=Some r ->
  VHasType E 0 g (view z) Y ->
  forall n,In n (map decl_name (expansion z)) -> In n (SeedBudget.names r) -> False.
Proof.
  induction z as [t|m s T z ih|q z ih];intros k Y hit last ty n mem use.
  - discriminate.
  - pose proof (last_hit hit last) as inst.
    cbn [inner] in last. destruct (ReferenceWhnf.opens s) eqn:op;[|discriminate].
    rewrite named_in in mem by assumption. destruct mem as [<-|later].
    + destruct (SeedBudget.suffix inst use) as [v [bind [key _]]].
      pose proof (@bare env v bind k _ hit (f_equal const (eq_sym key))) as empty.
      cbn [inner] in empty. rewrite op in empty. congruence.
    + exact (ih 0 Y (proj2 hit) last (@follow m s T z k Y hit op ty) n later use).
  - pose proof (@argument env tr E G state q _ _ (proj1 hit) ty) as arg.
    cbn [inner] in last. destruct (inner z) eqn:endpoint.
    + exact (ih k _ (proj2 hit) last arg n mem use).
    + injection last as <-. exact (@operand q (proj1 hit) z k (proj2 hit) endpoint arg n mem use).
Qed.
End History.

Print Assumptions bare.
Print Assumptions named_in.
Print Assumptions follow.
Print Assumptions operand.
Print Assumptions separate.
