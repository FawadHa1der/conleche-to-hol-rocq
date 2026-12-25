(** A public call through both rows spends three units to get
    started. The entire applied lambda has the original fuel after
    that check. Erasing an unused argument costs one unit of fuel.
    Both equations are stable under later admission. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy WhnfPolicy SemanticModel.
From Joint Require Import Arrows BottomWorld BottomView BottomSelf PrefixMatchAlias SeedTower ArrowMachine.
From Joint Require PolicyLocal BottomRawInfer ComposeImage.
From Front Require Import HeadScan HeadStep.
From Front Require HeadExact.
From Bridge Require Bare Chronology.
From Live Require Twins.
From Zeta Require LetCases.
From Least Require Install Route.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition installed u t env :=
  find_decl Twins.c env=Some (entry exposed Twins.c [] (Install.signature u) Twins.link) /\
  find_decl Twins.z env=Some (Install.first u t).

Lemma here u t : installed u t (Install.rows u t).
Proof. split;reflexivity. Qed.

Lemma later u t env h rs out :
  installed u t env -> check_declarations h env rs=Accept out -> installed u t out.
Proof.
  intros [c z] ok. split.
  - exact (proj1 (@Chronology.earlier h env rs out ok _ _ c)).
  - exact (proj1 (@Chronology.earlier h env rs out ok _ _ z)).
Qed.

Section Rows.
Variables (u:Arrows.tree) (t:tm Arrows.tree) (env:environment).
Hypothesis hit:installed u t env.
Variables (mode:reduction_mode) (ps:list name) (g:context).
Local Abbreviation run m f := (run_whnf_rounds m (step mode env ps g f)).
Local Abbreviation evaluate f := (whnf_method (checker_mode mode f env ps) g).

Lemma enters f x :
  step mode env ps g (S f) (call Twins.c x)=Accept (WhnfContinue (EApp Twins.link x)).
Proof.
  change (call Twins.c x) with (start false (call Twins.c x)).
  rewrite (@Bare.initial mode env ps g Twins.c Twins.c (Install.signature u) HintOpaque
    (Some Twins.link) (proj1 hit) (S f) false x). now destruct x.
Qed.

Lemma opening f m x :
  run (S (S m)) (S (S f)) (call Twins.c x)=
  run m (S (S f)) (EApp (body (Arrows.lam Twins.b t)) x).
Proof.
  cbn [run_whnf_rounds]. rewrite enters. cbn [Syntax.bind run_whnf_rounds].
  change Twins.link with (ELam NameAnon BDefault (paint Twins.b) (wrap [Twins.z] (EBVar 0))).
  rewrite (@HeadStep.after mode env ps g (S (S f)) _ _ _ [Twins.z] x).
  change (wrap [Twins.z] x) with (call Twins.z x).
  rewrite (@Bare.initial mode env ps g Twins.z Twins.z (Install.signature u) HintOpaque
    (Some (Twins.lam (body t))) (proj2 hit) (S (S f)) true x),BottomView.lambda.
  now destruct x.
Qed.

Lemma small fuel x : fuel<3 -> evaluate fuel (call Twins.c x)=Decline OutOfFuel.
Proof.
  destruct fuel as [|[|[|f]]];[reflexivity|destruct mode;reflexivity| |lia].
  change (2<3 -> run (whnf_round_limit mode) 1 (call Twins.c x)=Decline OutOfFuel).
  destruct (whnf_round_limit mode) as [|m];[reflexivity|].
  cbn [run_whnf_rounds]. rewrite enters. cbn [Syntax.bind]. destruct m;reflexivity.
Qed.

(** For open bodies keep the outer application intact. Reducing the
    body before the argument arrives can split a single beta batch. *)
Theorem applied fuel x target qs :
  program g (EApp (body (Arrows.lam Twins.b t)) x) -> core_supported target x=true ->
  evaluate fuel (call Twins.c x)=
    if 3<=?fuel then whnf fuel target qs g (EApp (body (Arrows.lam Twins.b t)) x)
    else Decline OutOfFuel.
Proof.
  intros pg supported. destruct (Nat.leb_spec 3 fuel) as [le|lt];[|now apply small].
  destruct fuel as [|[|[|f]]];try lia.
  change (evaluate (S (S (S f))) (call Twins.c x)) with
    (run (whnf_round_limit mode) (S (S f)) (call Twins.c x)).
  destruct (LetCases.enough mode) as [m eq]. rewrite eq,opening.
  transitivity (core (S (S (S f))) env ps g (EApp (body (Arrows.lam Twins.b t)) x)).
  - exact (@ComposeImage.local mode env ps g Twins.a _ m (S (S f)) false pg).
  - apply Route.local;[exact pg|]. cbn [core_supported]. now rewrite BottomRawInfer.support,supported.
Qed.

Theorem constant fuel x target qs : Arrows.scoped 0 t ->
  evaluate fuel (call Twins.c x)=
    if 3<=?fuel then whnf (fuel-1) target qs g (body t)
    else Decline OutOfFuel.
Proof.
  intro sc. destruct (Nat.leb_spec 3 fuel) as [le|lt];[|now apply small].
  destruct fuel as [|[|[|f]]];try lia.
  change (evaluate (S (S (S f))) (call Twins.c x)) with
    (run (whnf_round_limit mode) (S (S f)) (call Twins.c x)).
  destruct (LetCases.enough mode) as [m eq]. rewrite eq,opening.
  replace (S (S (S f))-1) with (S (S f)) by lia.
  transitivity (core (S (S f)) env ps g (body t)).
  - exact (@PolicyLocal.ignore mode env ps g (S f) m Twins.b t x sc).
  - apply Route.local;[|apply BottomRawInfer.support].
    exists 0,bottom,t. split;[intros i lt;lia|auto].
Qed.
End Rows.

Print Assumptions here.
Print Assumptions later.
Print Assumptions enters.
Print Assumptions opening.
Print Assumptions small.
Print Assumptions applied.
Print Assumptions constant.

Lemma preflight env ps g x fuel : core_supported env x=true ->
  whnf fuel env ps g (call Twins.c x)=
    whnf_method (checker_mode NormalReduction fuel env ps) g (call Twins.c x).
Proof.
  intro ok. destruct fuel as [|f];[reflexivity|].
  change (call Twins.c x) with (wrap [Twins.c] x). unfold whnf,checker.
  now rewrite HeadExact.supported,ok.
Qed.

Theorem discard u t live g ps x fuel env qs :
  installed u t live -> Arrows.scoped 0 t -> core_supported live x=true ->
  whnf fuel live ps g (call Twins.c x)=
    if 3<=?fuel then whnf (fuel-1) env qs g (body t)
    else Decline OutOfFuel.
Proof.
  intros hit sc ok. rewrite preflight by assumption.
  exact (@constant u t live hit NormalReduction ps g fuel x env qs sc).
Qed.

Definition applied_term t x:=Arrows.app (Arrows.lam Twins.b t) x.

Theorem replace u t live g ps x fuel env qs :
  installed u t live -> program g (body (applied_term t x)) ->
  whnf fuel live ps g (call Twins.c (body x))=
    if 3<=?fuel then whnf fuel env qs g (body (applied_term t x))
    else Decline OutOfFuel.
Proof.
  intros hit pg. rewrite preflight by apply BottomRawInfer.support.
  exact (@applied u t live hit NormalReduction ps g fuel _ env qs pg (BottomRawInfer.support _ _)).
Qed.

Theorem query u t live fuel env qs :
  installed u t live -> Arrows.scoped 1 t ->
  whnf fuel live [] empty_context Least.Install.query=
    if 3<=?fuel then whnf fuel env qs empty_context (body (applied_term t (ident Twins.a)))
    else Decline OutOfFuel.
Proof.
  intros hit sc. apply (@replace u t live empty_context [] (ident Twins.a) fuel env qs hit).
  exists 0,bottom,(applied_term t (ident Twins.a)).
  split;[intros i lt;lia|]. split;[exact (conj sc (Nat.lt_0_succ _))|reflexivity].
Qed.

Theorem method u t mode fuel env qs : Arrows.scoped 0 t ->
  whnf_method (checker_mode mode fuel (Install.rows u t) []) empty_context Least.Install.query=
    if 3<=?fuel then whnf (fuel-1) env qs empty_context (body t)
    else Decline OutOfFuel.
Proof.
  exact (@constant u t _ (here u t) mode [] empty_context fuel (body (ident Twins.a)) env qs).
Qed.

Theorem public u t fuel env qs : Arrows.scoped 0 t ->
  whnf fuel (Install.rows u t) [] empty_context Least.Install.query=
    if 3<=?fuel then whnf (fuel-1) env qs empty_context (body t)
    else Decline OutOfFuel.
Proof.
  intro sc. exact (@discard u t _ empty_context [] _ fuel env qs (here u t)
    sc (BottomRawInfer.support _ (ident Twins.a))).
Qed.

Definition price p:=Nat.max 3 (S p).

Lemma fits p f : ((3<=?f) && (p<=?f-1))=(price p<=?f).
Proof. apply Bool.eq_true_iff_eq. unfold price. rewrite andb_true_iff,!Nat.leb_le,Nat.max_lub_iff. lia. Qed.

Theorem transfer u t mode fuel env qs p y :
  Arrows.scoped 0 t ->
  (forall f,whnf f env qs empty_context (body t)=
    if p<=?f then Accept y else Decline OutOfFuel) ->
  whnf_method (checker_mode mode fuel (Install.rows u t) []) empty_context Least.Install.query=
    if price p<=?fuel then Accept y else Decline OutOfFuel.
Proof.
  intros sc curve. rewrite (@method u t mode fuel env qs sc),curve,<-fits. now destruct (3<=?fuel).
Qed.

Theorem shift u t fuel env qs p y :
  Arrows.scoped 0 t ->
  (forall f,whnf f env qs empty_context (body t)=
    if p<=?f then Accept y else Decline OutOfFuel) ->
  whnf fuel (Install.rows u t) [] empty_context Least.Install.query=
    if price p<=?fuel then Accept y else Decline OutOfFuel.
Proof.
  intros sc curve. rewrite (@public u t fuel env qs sc),curve,<-fits. now destruct (3<=?fuel).
Qed.

Print Assumptions preflight.
Print Assumptions discard.
Print Assumptions replace.
Print Assumptions query.
Print Assumptions method.
Print Assumptions public.
Print Assumptions fits.
Print Assumptions transfer.
Print Assumptions shift.
