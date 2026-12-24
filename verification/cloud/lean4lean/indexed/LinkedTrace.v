(** A well-typed source makes every selected local computation
    terminate. Its labelled reduction preserves the declarative type.
    The third case keeps an actual unevaluated suffix. *)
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

From Joint Require Import LinkedBeta.

From Joint Require Import LinkedFold.

Definition residual env E g w t Y y :=
  exists tail u, Forall (known env) tail /\ y=wrap tail (body u) /\
    VIsDefEq E 0 g (seen w t) (seen tail u) Y.

Section Linked.
Variables (env:environment) (tr:list VDecl) (E:VEnv) (G:list Arrows.tree).
Hypotheses (parts:chunks env) (state:certified env tr E).
Let wf:=VEnvDeclsWF_to_VEnvWF (PrefixMatchBridge.history state).
Let inj:=safe state.
Let ok:=valid wf 0 G.
Let g:=telescope G.

Lemma terminates t : VExprWF E 0 g (labelled B t) ->
  Arrows.scoped (length G) t /\ wh_halts (forget t).
Proof.
  intro typ. destruct (@BottomProgram.recover E wf inj 0 G t typ) as [T good].
  exact (conj (DLeafMachine.scope good) (DLeafRealize.normal good)).
Qed.

Lemma local_image t x Y y : VIsDefEq E 0 g x (labelled B t) Y ->
  image (body t) y ->
  exists u, y=body u /\ VIsDefEq E 0 g x (labelled B u) Y /\
    forall pat,VWHRedS E 0 pat g (labelled B t) (labelled B u) /\
               VWHNF E 0 pat g (labelled B u).
Proof.
  intros eq hit. unfold body in hit. rewrite PolicyTrace.labelled in hit.
  destruct hit as [u [path [-> done]]].
  assert (run:forall pat,VWHRedS E 0 pat g (labelled B t) (labelled B u))
    by (intro pat;rewrite labelled_wh_image;now exists u).
  exists u. split;[reflexivity|]. split.
  - exact (VIsDefEq_trans_l wf inj ok eq
      (SafeBeta.safe_wh_star wf inj ok (run vpat_empty) (VIsDefEq_refl_r eq))).
  - intro pat. split;[apply run|now apply labelled_whnf].
Qed.

Lemma choice w t Y : Forall (known env) w -> VHasType E 0 g (seen w t) Y ->
  PolicyTrace.observes (target w) (forget t).
Proof.
  intros valid ty. pose proof (VIsDefEq_refl_r
    (@LinkedFold.fold env tr E G parts state w t Y valid ty)) as good.
  destruct (target w);cbn [chosen] in good;[| |exact I];
    exact (proj2 (terminates (ex_intro _ _ good))).
Qed.

Theorem preserve w t Y y :
  Forall (known env) w -> VHasType E 0 g (seen w t) Y ->
  output (target w) (body t) y -> residual env E g w t Y y.
Proof.
  intros valid ty hit.
  pose proof (@LinkedFold.fold env tr E G parts state w t Y valid ty) as eq.
  pose proof (retains valid) as kept.
  destruct (target w) as [|s|tail];cbn [chosen] in eq;cbn [output] in hit.
  - destruct (@local_image t _ Y y eq hit) as [u [-> [red _]]].
    exists [],u. split;[constructor|auto].
  - destruct (@local_image s _ Y y eq hit) as [u [-> [red _]]].
    exists [],u. split;[constructor|auto].
  - exists tail,t. auto.
Qed.
End Linked.

Print Assumptions terminates.
Print Assumptions local_image.
Print Assumptions choice.
Print Assumptions preserve.
