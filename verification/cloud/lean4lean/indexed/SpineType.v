(** Semantic synthesis for heterogeneous nested calls. The induction
    uses only the declared arrow types of the named heads. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows StratChain Universal WeakHead LabelledProgram
  CallReader ArrowReader ArrowMachine.
From Joint Require DLeafSimple DLeafDecide DLeafMachine DLeafRealize SafeBeta.
From Joint Require Import BottomWorld PrefixMatchAlias BottomView AtomCost BottomCost.
From Joint Require AtomView BottomProgram BottomAdmit BottomCompare BottomInfer
  BottomCheck BottomPublic CrossBase ReferenceInfer ReferencePublic.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import PrefixMatchReplay PrefixMatchRead PrefixMatch PrefixMatchBridge
  PrefixMatchStream MotiveDeclHistory SpineInfer.

Definition declares E U G e :=
  VHasType E U (telescope G) (VConst (key e) []) (A (arr (dom e) (cod e))).

Lemma lookup env tr E G es : certified env tr E -> Forall (found env) es ->
  Forall (declares E 0 G) es.
Proof.
  intro state. induction 1 as [|e es [s [v hit]] all ih];constructor;[|assumption].
  exact (@ReferencePublic.operator env (key e) s (dom e) (cod e) v hit tr E state G).
Qed.

Lemma success e es G t b :
  snd (cost (e::es) G t)=returns b <->
    b=cod e /\ exists a, snd (cost es G t)=returns a /\ BottomCompare.same (dom e) a=true.
Proof.
  cbn [cost supplied]. destruct (cost es G t) as [x [a|d]];cbn [supplied fst snd].
  - destruct (BottomCompare.same (dom e) a) eqn:eq.
    + split;[intro H;injection H as <-;split;[reflexivity|now exists a]|intros [-> _];reflexivity].
    + split;[discriminate|intros [_ (a' & hit & good)];congruence].
  - split;[discriminate|intros [_ (a' & hit & _)];discriminate].
Qed.

Section Ambient.
Context {E:VEnv} (wf:VEnvWF E) (inj:DefEqInjectivity E).
Variables (U:nat) (G:list Arrows.tree).
Let g:=telescope G.
Let ok:=valid wf U G.

Lemma argument e es t : declares E U G e ->
  VExprWF E U g (readback (e::es) t) -> VHasType E U g (readback es t) (A (dom e)).
Proof.
  intros op [Y typed]. cbn [readback] in typed.
  destruct (VHasType_app_inv wf ok typed) as [D [R [fn arg]]].
  pose proof (VIsDefEq_uniqU wf inj ok op fn) as pi. rewrite fork in pi.
  destruct (proj1 (VIsDefEqU_forallE_inv wf inj ok pi)) as [u dom].
  exact (VDF_defeqDF (VDF_symm dom) arg).
Qed.

Lemma sound es t a : Forall (declares E U G) es -> snd (cost es G t)=returns a ->
  VHasType E U g (readback es t) (A a).
Proof.
  intro all. revert a. induction all as [|e es op all ih];intros a yes.
  - apply (@BottomProgram.accepted E wf inj U G t a).
    rewrite <-BottomCost.source. unfold meaning. cbn [cost] in yes. now rewrite yes.
  - apply success in yes as [-> (b & hit & eq)]. apply BottomCompare.agrees in eq.
    apply BottomWorld.same in eq.
    assert (arg:VHasType E U g (readback es t) (A (dom e))) by (rewrite eq;now apply ih).
    unfold declares in op. rewrite fork in op.
    pose proof (VHasType_app op arg) as app. now rewrite BottomWorld.fixed in app.
Qed.

Lemma recover es t : Forall (declares E U G) es ->
  VExprWF E U g (readback es t) -> exists a,snd (cost es G t)=returns a.
Proof.
  induction 1 as [|e es op all ih];intro good.
  - apply (@BottomProgram.inhabits E wf inj U G t) in good.
    rewrite <-BottomCost.source in good. unfold meaning in good. cbn [cost].
    destruct (snd (analyze G t));[now eexists|contradiction].
  - pose proof (@argument e es t op good) as arg.
    destruct (ih (ex_intro _ _ arg)) as [a hit]. exists (cod e). apply success.
    split;[reflexivity|]. exists a. split;[assumption|apply BottomCompare.agrees].
    exact (proj1 (@rigid E wf inj U _ (dom e) a ok)
      (VIsDefEq_uniqU wf inj ok arg (@sound es t a all hit))).
Qed.

Theorem principal es t Y : Forall (declares E U G) es ->
  (VHasType E U g (readback es t) Y <->
   exists a,snd (cost es G t)=returns a /\ VIsDefEqU E U g (A a) Y).
Proof.
  intro all. split.
  - intro ty. destruct (@recover es t all (ex_intro _ _ ty)) as [a hit].
    exists a. split;[assumption|exact (VIsDefEq_uniqU wf inj ok (@sound es t a all hit) ty)].
  - intros (a & hit & eq). exact (VDF_defeqDF (VIsDefEqU_of_l wf inj ok eq (formed wf U g a))
      (@sound es t a all hit)).
Qed.

Theorem accepted es t c : Forall (declares E U G) es ->
  (BottomCheck.decision (cost es G t) c=Accept tt <->
   VHasType E U g (readback es t) (A c)).
Proof.
  intro all. rewrite (@principal es t (A c) all).
  unfold BottomCheck.decision. destruct (snd (cost es G t)) as [a|e].
  - unfold require. destruct (BottomCompare.same a c) eqn:test.
    + split;[intro;exists a;split;[reflexivity|]|reflexivity].
      apply (@rigid E wf inj U _ a c ok). now apply BottomCompare.agrees.
    + split;[discriminate|]. intros [b [eq rel]]. injection eq as <-.
      apply (@rigid E wf inj U _ a c ok) in rel. apply BottomCompare.agrees in rel. congruence.
  - split;[discriminate|intros [a [eq _]];discriminate].
Qed.
End Ambient.

Section Public.
Variables (env:environment) (tr:list VDecl) (E:VEnv).
Hypothesis state : certified env tr E.
Let wf:=VEnvDeclsWF_to_VEnvWF (history state).
Let inj:=safe state.

Theorem inference es G t f : Forall (found env) es ->
  ((exists X,infer f env [] (ctx G) (term es t)=Accept X) <->
   S (fst (cost es G t))<=f /\ VExprWF E 0 (telescope G) (readback es t)).
Proof.
  intro hit. pose proof (@lookup env tr E G es state hit) as all.
  setoid_rewrite (@SpineInfer.inference env es G t f hit).
  destruct (Nat.leb_spec (S (fst (cost es G t))) f).
  - split.
    + intros [X ok]. destruct (snd (cost es G t)) as [a|e] eqn:yes;[|discriminate].
      split;[assumption|]. exact (ex_intro _ _ (@sound E wf inj 0 G es t a all yes)).
    + intros [_ v]. destruct (@recover E wf inj 0 G es t all v) as [a yes]. rewrite yes. now eexists.
  - split;[intros [X bad];discriminate|intros [bad _];lia].
Qed.

Theorem checking es G t c f : Forall (found env) es ->
  (check f env [] (ctx G) (term es t) (paint c)=Accept tt <->
   BottomCheck.price (cost es G t) c<=f /\ VHasType E 0 (telescope G) (readback es t) (A c)).
Proof.
  intro hit. rewrite (@SpineInfer.checking env es G t c f hit).
  rewrite <-(@accepted E wf inj 0 G es t c (@lookup env tr E G es state hit)).
  destruct (Nat.leb_spec (BottomCheck.price (cost es G t) c) f);[tauto|].
  split;[discriminate|intros [bad _];lia].
Qed.
End Public.

Print Assumptions lookup.
Print Assumptions success.
Print Assumptions argument.
Print Assumptions sound.
Print Assumptions recover.
Print Assumptions principal.
Print Assumptions accepted.
Print Assumptions inference.
Print Assumptions checking.
