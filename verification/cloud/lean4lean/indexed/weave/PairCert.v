(** Exact public and declarative checks for two independent bodies.
    Expansion uses each defining equation from the original history. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas SubstTheory StrongTyping PatternConfluence
  EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows LabelledProgram CallReader BottomWorld BottomView
  PrefixMatchAlias PrefixMatch PrefixMatchBridge PrefixMatchStream
  MotiveDeclHistory SeedTower.
From Joint Require BottomAdmit BottomHistory BottomProgram DLeafSimple DLeafDecide DLeafMachine
  AtomProof SeedDelta SpineInfer SpineType BottomCheck AfterRun BottomEntry.
From Front Require HeadStep.
From Live Require Twins.
From Least Require Install Domain DomainCert.
From Weave Require Import Pair.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Local Abbreviation derives := (typed (DLeafSimple.compatible bit)).
Definition invoke x := VApp (VConst Twins.c []) (VApp (VConst Twins.z []) x).
Definition inline (a b:tree) t r x := Arrows.app (Arrows.lam b r) (Arrows.app (Arrows.lam a t) x).
Definition contract (t r x:tm tree) := Arrows.sub 0 (Arrows.sub 0 x t) r.

Section Rows.
Variables (a b d:Arrows.tree) (t r:tm Arrows.tree).
Local Abbreviation env:=(rows a b d t r).

Lemma extend f out :
  admit f (Domain.rows a b t) (submit exposed Twins.c [] (paint (arr b d)) (Domain.value b r))=Accept out
  <-> Domain.bill b d r<=f /\ derives [b] r d /\ out=env.
Proof.
  unfold rows,Domain.value,Domain.bill. rewrite <-BottomView.lambda.
  rewrite BottomEntry.value_ok,Domain.inside by discriminate || reflexivity.
  change (find_decl Twins.c (Domain.rows a b t)) with (@None declaration).
  unfold BottomAdmit.add. tauto.
Qed.

Theorem public f out : check_declarations f [] (inputs a b d t r)=Accept out <->
  bill a b d t r<=f /\ derives [a] t b /\ derives [b] r d /\ out=env.
Proof.
  unfold inputs,bill. rewrite AfterRun.snoc,Nat.max_lub_iff.
  split.
  - intros (e&inner&outer). apply Domain.public in inner as (room&ty&->).
    apply extend in outer. tauto.
  - intros [[i j] [it [rt ->]]]. exists (Domain.rows a b t).
    rewrite Domain.admitted,extend. auto.
Qed.

Lemma pieces : chunks env.
Proof. apply constant_ok,DomainCert.pieces. Qed.

Theorem cert : certifiable env <-> derives [a] t b /\ derives [b] r d.
Proof.
  unfold rows,Domain.value. rewrite <-BottomView.lambda.
  change (certifiable (BottomAdmit.add (Domain.rows a b t) Twins.c exposed (Arrows.lam b r)
    (arr b d)) <-> derives [a] t b /\ derives [b] r d).
  rewrite (@BottomHistory.certified_exact (Domain.rows a b t) Twins.c exposed
    (Arrows.lam b r) (arr b d) (DomainCert.pieces a b t)),DomainCert.cert,Domain.inside.
  change (find_decl Twins.c (Domain.rows a b t)) with (@None declaration).
  intuition discriminate.
Qed.

Theorem realized : realizable env <-> derives [a] t b /\ derives [b] r d.
Proof. rewrite <-(BottomHistory.validation pieces). exact cert. Qed.

Lemma found : Forall (SpineInfer.found env) (path a b d).
Proof.
  constructor;[exists exposed,(Domain.value b r);reflexivity|].
  constructor;[exists exposed,(Domain.value a t);reflexivity|constructor].
Qed.

Section History.
Variables (tr:list VDecl) (E:VEnv).
Hypothesis state:certified env tr E.
Let wf:=VEnvDeclsWF_to_VEnvWF (history state).
Let both:=proj1 cert (ex_intro _ tr (ex_intro _ E state)).

Lemma delta G name src dst v : derives [src] v dst ->
  find_decl name env=Some (entry exposed name [] (paint (arr src dst)) (Domain.value src v)) ->
  VIsDefEq E 0 (telescope G) (VConst name []) (labelled B (Arrows.lam src v))
    (VForallE (A src) (A dst)).
Proof.
  intros ty hit. assert (scope:Arrows.scoped 0 (Arrows.lam src v)) by exact (DLeafMachine.scope ty).
  pose proof (@BottomAdmit.read_body _ scope) as read_v. rewrite BottomView.lambda in read_v.
  rewrite <-fork.
  exact (@SeedDelta.delta _ tr E G pieces state name exposed (arr src dst)
    (Domain.value src v) _ hit eq_refl read_v).
Qed.

Theorem unfold_both G x : VHasType E 0 (telescope G) (labelled B x) (A a) ->
  VIsDefEq E 0 (telescope G) (invoke (labelled B x)) (labelled B (inline a b t r x)) (A d).
Proof.
  intro input. destruct (installed a b d t r) as [iz ic].
  pose proof (VDF_appDF (@delta G _ _ _ _ (proj1 both) iz) input) as inner.
  rewrite BottomWorld.fixed in inner.
  pose proof (VDF_appDF (@delta G _ _ _ _ (proj2 both) ic) inner) as outer.
  now rewrite BottomWorld.fixed in outer.
Qed.

Lemma beta G src dst v x : derives [src] v dst ->
  VHasType E 0 (telescope G) (labelled B x) (A src) ->
  VIsDefEq E 0 (telescope G) (labelled B (Arrows.app (Arrows.lam src v) x))
    (labelled B (Arrows.sub 0 x v)) (A dst).
Proof.
  intros ty arg. assert (inside:derives (src::G) v dst).
  { apply AtomProof.of_synth.
    change (DLeafDecide.synth bit ([src]++G) v=Some (DLeafSimple.classify bit dst)).
    rewrite Install.context by exact (DLeafMachine.scope ty). now apply DLeafDecide.computes. }
  pose proof (VDF_beta (@BottomProgram.sound E wf 0 _ _ _ inside) arg) as step.
  rewrite labelled_beta. rewrite BottomWorld.fixed in step. exact step.
Qed.

Theorem composed G x : derives G x a ->
  VIsDefEq E 0 (telescope G) (invoke (labelled B x)) (labelled B (contract t r x)) (A d).
Proof.
  intro arg. pose proof (@BottomProgram.sound E wf 0 G x a arg) as input.
  destruct (installed a b d t r) as [iz ic].
  pose proof (VDF_appDF (@delta G _ _ _ _ (proj1 both) iz) input) as unroll.
  rewrite BottomWorld.fixed in unroll.
  pose proof (VDF_trans unroll (@beta G _ _ _ x (proj1 both) input)) as inner.
  pose proof (VDF_appDF (@delta G _ _ _ _ (proj2 both) ic) inner) as outer.
  rewrite BottomWorld.fixed in outer.
  exact (VDF_trans outer (@beta G _ _ _ _ (proj2 both) (VIsDefEq_refl_r inner))).
Qed.

Theorem argument G x :
  VHasType E 0 (telescope G) (invoke (labelled B x)) (A d) <-> derives G x a.
Proof.
  split.
  - intro call. pose proof (@SpineType.lookup _ tr E G _ state found) as decls.
    pose proof (@SpineType.argument E wf (safe state) 0 G (SpineInfer.link Twins.c b d)
      [SpineInfer.link Twins.z a b] x (Forall_inv decls) (ex_intro _ _ call)) as middle.
    apply (@BottomProgram.exact_type E wf (safe state) 0 G x a).
    exact (@SpineType.argument E wf (safe state) 0 G (SpineInfer.link Twins.z a b) [] x
      (Forall_inv (Forall_inv_tail decls)) (ex_intro _ _ middle)).
  - intro arg. exact (VIsDefEq_refl_l (@composed G x arg)).
Qed.
End History.

Theorem correspondence G x f :
  executes a b d t r G x f <->
  charge a b d t r G x<=f /\ exists tr E,certified env tr E /\
    VHasType E 0 (telescope G) (invoke (labelled B x)) (A d).
Proof.
  unfold executes,charge. rewrite Nat.max_lub_iff. split.
  - intros (e & install & check). apply public in install as (le & it & rt & ->).
    destruct (proj2 cert (conj it rt)) as (tr & E & state).
    destruct (proj1 (@SpineType.checking _ tr E state _ G x d f found) check) as [room call].
    split;[auto|]. exists tr,E. exact (conj state call).
  - intros [[le room] (tr & E & state & call)]. exists env. split.
    + destruct (proj1 cert (ex_intro _ tr (ex_intro _ E state))) as [it rt].
      rewrite public. auto.
    + exact (proj2 (@SpineType.checking _ tr E state _ G x d f found) (conj room call)).
Qed.

Theorem exact G x f :
  executes a b d t r G x f <->
  charge a b d t r G x<=f /\ derives [a] t b /\ derives [b] r d /\ derives G x a.
Proof.
  rewrite correspondence. split.
  - intros [le (tr & E & state & call)].
    destruct (proj1 cert (ex_intro _ tr (ex_intro _ E state))) as [it rt].
    exact (conj le (conj it (conj rt (proj1 (@argument tr E state G x) call)))).
  - intros [le [it [rt ty]]]. destruct (proj2 cert (conj it rt)) as (tr & E & state).
    split;[assumption|]. exists tr,E. exact (conj state (proj2 (@argument tr E state G x) ty)).
Qed.
End Rows.

Print Assumptions extend.
Print Assumptions public.
Print Assumptions pieces.
Print Assumptions cert.
Print Assumptions realized.
Print Assumptions found.
Print Assumptions delta.
Print Assumptions unfold_both.
Print Assumptions beta.
Print Assumptions composed.
Print Assumptions argument.
Print Assumptions correspondence.
Print Assumptions exact.
