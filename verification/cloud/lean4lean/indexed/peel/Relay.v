(** Arbitrary forwarding words with metadata around the entire body.
    The next named call gets the original depth back after its core
    lookup. For an exposed local payload the depth charge survives. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker EagerPolicy WhnfPolicy SemanticModel.
From Joint Require Import WeakHead LabelledProgram ArrowReader ArrowMachine.
From Joint Require PolicyCore.
From Front Require Import HeadScan HeadStep.
From Bridge Require Bare Release.
From Depth Require Budget.
From Live Require Import Metadata.
From Peel Require Import Strip.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition ordinary env n := Budget.named env n \/ find_decl n env=None.

Lemma beta_word j b a h u t :
  core_beta (ELam j b a (layers h (wrap u (EBVar 0)))) [t]=layers h (wrap u t).
Proof.
  assert (eq:instantiate_many (layers h (wrap u (EBVar 0))) [t]=layers h (wrap u t)).
  { induction h as [|h ih];[|exact (f_equal EMData ih)].
    induction u as [|n u ih];[reflexivity|exact (f_equal (call n) ih)]. }
  change (core_beta_collect (layers h (wrap u (EBVar 0))) [] [t]=layers h (wrap u t)).
  destruct (layers h (wrap u (EBVar 0)));exact eq.
Qed.

Section Run.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context).
Local Abbreviation run m f := (run_whnf_rounds m (step mode env ps g f)).
Local Abbreviation local f := (PolicyCore.local mode f env ps g).

Lemma inside f j b a h u t :
  whnf_core_step (checker_mode mode f env ps) f env ps false g
    (EApp (ELam j b a (layers h (wrap u (EBVar 0)))) t)=local (f-h) (wrap u t).
Proof.
  destruct f as [|f];[reflexivity|].
  change (local (S f) (core_beta (ELam j b a (layers h (wrap u (EBVar 0)))) [t])=
    local (S f-h) (wrap u t)).
  rewrite beta_word. apply Metadata.depth.
Qed.

Lemma lookup f n t : ordinary env n ->
  local f (call n t)=
    if 2<=?f then match find_decl n env with
                   | None=>Reject UnknownConstant
                   | Some _=>Accept (call n t) end
    else Decline OutOfFuel.
Proof.
  intros [found|miss].
  - unfold PolicyCore.local. rewrite (@Budget.paid mode env ps g f n t found).
    destruct found as (i & ty & hint & v & hit). now rewrite hit.
  - rewrite miss. destruct f as [|[|f]];[reflexivity|reflexivity|].
    assert (head:whnf_core_method (checker_mode mode (S f) env ps) false g (EConst n [])=
      Reject UnknownConstant).
    { change ((_ <- get_constant env ps n [] ;; Accept (EConst n []))=Reject UnknownConstant).
      unfold get_constant. now rewrite miss. }
    rewrite PolicyCore.expand_core. unfold call. cbn [whnf_core_step core_spine].
    now rewrite head.
Qed.

Lemma restore m f j b a h u t x n r :
  u++t=n::r -> ordinary env n ->
  run m f (EApp (ELam j b a (layers h (wrap u (EBVar 0)))) (wrap t x))=
    if h+2<=?f then run m f (call n (wrap r x)) else Decline OutOfFuel.
Proof.
  intros split found. destruct m as [|m];[destruct (_<=?_);reflexivity|].
  cbn [run_whnf_rounds]. unfold step,whnf_round_step.
  rewrite inside,<-join,split. change (wrap (n::r) x) with (call n (wrap r x)).
  rewrite (@lookup _ _ _ found).
  change (whnf_core_step (checker_mode mode f env ps) f env ps false g (call n (wrap r x)))
    with (local (S f) (call n (wrap r x))). rewrite (@lookup _ _ _ found).
  destruct (Nat.leb_spec (h+2) f).
  - rewrite (proj2 (Nat.leb_le 2 (f-h))) by lia.
    rewrite (proj2 (Nat.leb_le 2 (S f))) by lia. reflexivity.
  - rewrite (proj2 (Nat.leb_gt 2 (f-h))) by lia. reflexivity.
Qed.

Theorem raw p m f k h u t x n r :
  binds env k h (wrap u (EBVar 0)) -> u++t=n::r -> ordinary env n ->
  run (S m) f (start p (call k (wrap t x)))=
    if enter p f then
      if Bare.hook k (wrap t x) then Decline UnsupportedExpression else
        if h+2<=?f then run m f (call n (wrap r x)) else Decline OutOfFuel
    else Decline OutOfFuel.
Proof.
  intros (i & ty & hint & j & b & a & hit) split found.
  cbn [run_whnf_rounds]. rewrite (@Bare.initial mode env ps g k i ty hint _ hit f p (wrap t x)).
  destruct (enter p f);[|reflexivity]. destruct (Bare.hook _ _);[reflexivity|].
  exact (@restore m f j b a h u t x n r split found).
Qed.

Theorem next p m f k h u t x n r :
  binds env k h (wrap u (EBVar 0)) -> u++t=n::r -> ordinary env n -> safe x ->
  run (S m) f (start p (call k (wrap t x)))=
    if enter p f && (h+2<=?f) then run m f (call n (wrap r x)) else Decline OutOfFuel.
Proof.
  intros hit split found guard. rewrite (@raw p m f k h u t x n r hit split found).
  pose proof (safe_tail t guard k) as ok. rewrite Bare.native_test in ok.
  destruct (Bare.hook _ _);[discriminate|]. now destruct (enter p f).
Qed.

Theorem expose p m f k h x :
  binds env k h (EBVar 0) -> program g x ->
  run (S m) f (start p (call k x))=
    if enter p f && (0<?m) then core (f-h) env ps g x else Decline OutOfFuel.
Proof.
  intros (i & ty & hint & j & b & a & hit) pg.
  cbn [run_whnf_rounds]. rewrite (@HeadStep.first mode env ps g k i ty hint _ hit f p x
    (Release.local_safe pg)).
  destruct (enter p f);[|reflexivity]. destruct m as [|m];[reflexivity|].
  change (run (S m) f (EApp (ELam j b a (layers h (EBVar 0))) x)=core (f-h) env ps g x).
  assert (eq:whnf_core_step (checker_mode mode f env ps) f env ps false g
     (EApp (ELam j b a (layers h (EBVar 0))) x)=core (f-h) env ps g x).
  { transitivity (local (f-h) x);[exact (@inside f j b a h [] x)|]. now apply PolicyCore.stable. }
  destruct (@core_sound env ps g (f-h) x pg) as [miss|(y & yes & _ & quiet)].
  - rewrite miss in eq |- *. apply run_whnf_rounds_decline.
    unfold step,whnf_round_step. now rewrite eq.
  - rewrite yes in eq |- *. pose proof (quiet_finish quiet eq) as ok.
    unfold step. cbn [run_whnf_rounds]. now rewrite ok.
Qed.
End Run.

Print Assumptions beta_word.
Print Assumptions inside.
Print Assumptions lookup.
Print Assumptions restore.
Print Assumptions raw.
Print Assumptions next.
Print Assumptions expose.
