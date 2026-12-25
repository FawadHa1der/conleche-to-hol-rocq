(** A one-row installation. Both reduction policies agree with the
    ordinary application at every fuel. Relative to its substituted
    body, the cost is one unit, also for a divergent raw argument. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy WhnfPolicy SemanticModel DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows WeakHead LabelledProgram ArrowReader ArrowMachine
  BottomWorld BottomView PrefixMatchAlias SeedTower.
From Joint Require BottomRawInfer ComposeImage.
From Front Require Import HeadScan HeadStep.
From Front Require HeadExact.
From Bridge Require Bare Chronology.
From Live Require Twins.
From Zeta Require LetCases.
From Least Require Domain Route.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition applied (a:Arrows.tree) t p:=Arrows.app (Arrows.lam a t) p.
Definition installed a u t env :=
  find_decl Twins.z env=Some (entry exposed Twins.z [] (paint (arr a u)) (Domain.value a t)).

Lemma here a u t : installed a u t (Domain.rows a u t).
Proof. reflexivity. Qed.

Lemma later a u t env h rs out :
  installed a u t env -> check_declarations h env rs=Accept out -> installed a u t out.
Proof. intros hit ok. exact (proj1 (@Chronology.earlier h env rs out ok _ _ hit)). Qed.

Lemma beta a t p :
  core_beta (Domain.value a t) [body p]=body (Arrows.sub 0 p t).
Proof.
  assert (eq:core_beta (Domain.value a t) [body p]=instantiate_many (body t) [body p])
    by (destruct t;reflexivity).
  rewrite eq,instantiate_many_single. symmetry. exact (emit_beta bottom t p).
Qed.

Lemma contract a t p f env ps g :
  core (S f) env ps g (body (applied a t p))=
    core f env ps g (body (Arrows.sub 0 p t)).
Proof.
  rewrite <-(@beta a t p). unfold Domain.value.
  change (body (applied a t p)) with (EApp (body (Arrows.lam a t)) (body p)).
  rewrite BottomView.lambda.
  exact (@apply_batch env ps g NameAnon BDefault (paint a) (body t) (body p) [] f).
Qed.

Lemma arguments g n a t p : slots g n -> Arrows.scoped (S n) t -> Arrows.scoped n p ->
  program g (body (applied a t p)).
Proof.
  intros sg st sp. exists n,bottom,(applied a t p). exact (conj sg (conj (conj st sp) eq_refl)).
Qed.

Lemma opens a u t env mode ps g f m p :
  installed a u t env ->
  run_whnf_rounds (S m) (step mode env ps g (S f)) (call Twins.z (body p))=
  run_whnf_rounds m (step mode env ps g (S f)) (body (applied a t p)).
Proof.
  intro hit. cbn [run_whnf_rounds].
  change (call Twins.z (body p)) with (start false (call Twins.z (body p))).
  rewrite (@Bare.initial mode env ps g Twins.z Twins.z (paint (arr a u)) HintOpaque
    (Some (Domain.value a t)) hit (S f) false (body p)).
  change (body (applied a t p)) with (EApp (body (Arrows.lam a t)) (body p)).
  rewrite BottomView.lambda. now destruct p.
Qed.

Theorem method a u t live mode ps g p fuel env qs :
  installed a u t live -> program g (body (applied a t p)) ->
  whnf_method (checker_mode mode fuel live ps) g (call Twins.z (body p))=
    whnf fuel env qs g (body (applied a t p)).
Proof.
  intros hit pg. rewrite public_core by (assumption || apply BottomRawInfer.support).
  destruct fuel as [|[|f]];[reflexivity| |].
  - rewrite contract. destruct mode;reflexivity.
  - change (whnf_method _ _ _) with
      (run_whnf_rounds (whnf_round_limit mode) (step mode live ps g (S f)) (call Twins.z (body p))).
    destruct (LetCases.enough mode) as [m eq]. rewrite eq,(@opens a u t live mode ps g f _ p hit).
    transitivity (core (S (S f)) live ps g (body (applied a t p))).
    + exact (@ComposeImage.local mode live ps g Twins.a _ (S m) (S f) false pg).
    + rewrite <-(@public_core env qs g _ _ pg (BottomRawInfer.support _ _)).
      apply Route.local;[assumption|apply BottomRawInfer.support].
Qed.

Theorem public a u t live ps g p fuel env qs :
  installed a u t live -> program g (body (applied a t p)) ->
  whnf fuel live ps g (call Twins.z (body p))=
    whnf fuel env qs g (body (applied a t p)).
Proof.
  intros hit pg. rewrite <-(@method a u t live NormalReduction ps g p fuel env qs hit pg).
  destruct fuel as [|f];[reflexivity|]. change (call Twins.z (body p)) with (wrap [Twins.z] (body p)).
  unfold whnf,checker. now rewrite HeadExact.supported,BottomRawInfer.support.
Qed.

Theorem replace a u t live ps g p fuel env qs :
  installed a u t live -> program g (body (applied a t p)) ->
  whnf fuel live ps g (call Twins.z (body p))=
    whnf (fuel-1) env qs g (body (Arrows.sub 0 p t)).
Proof.
  intros hit pg. rewrite (@public a u t live ps g p fuel env qs hit pg).
  assert (after:program g (body (Arrows.sub 0 p t))).
  { exact (@progress_scope g _ _ pg
      (VRTC_head (@raw_emit bottom _ _ (labelled_head a t p)) VRTC_rfl)). }
  rewrite !public_core by (assumption || apply BottomRawInfer.support).
  destruct fuel as [|f];[reflexivity|]. replace (S f-1) with f by lia. apply contract.
Qed.

Theorem halts a u t p : Arrows.scoped 1 t -> Arrows.scoped 0 p ->
  ((exists f y,whnf f (Domain.rows a u t) [] empty_context (call Twins.z (body p))=Accept y)
    <-> wh_halts (Arrows.sub 0 (forget p) (forget t))).
Proof.
  intros st sp.
  assert (sg:slots empty_context 0) by (intros i lt;lia).
  pose proof (@arguments empty_context 0 a t p sg st sp) as pg.
  pose proof (@labelled_scope _ _ (labelled_head a t p) 0 (conj st sp)) as scope.
  pose proof (@halting [] [] empty_context 0 bottom B (Arrows.sub 0 p t)
    sg scope (readable [] 0)) as link.
  unfold forget in *. rewrite sub_map in link. rewrite <-link. split.
  - intros (f & y & yes). exists (f-1),y.
    now rewrite (@replace a u t _ [] empty_context p f [] [] (here a u t) pg) in yes.
  - intros (f & y & yes). exists (S f),y.
    rewrite (@replace a u t _ [] empty_context p (S f) [] [] (here a u t) pg).
    now replace (S f-1) with f by lia.
Qed.

Print Assumptions here.
Print Assumptions later.
Print Assumptions beta.
Print Assumptions contract.
Print Assumptions arguments.
Print Assumptions opens.
Print Assumptions method.
Print Assumptions public.
Print Assumptions replace.
Print Assumptions halts.
