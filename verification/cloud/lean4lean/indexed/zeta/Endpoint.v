(** When the remaining head has an observation, the original table
    and the analysis table have identical outcomes on local programs. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
From Joint Require Import ArrowMachine.
From Front Require Import HeadScan HeadStep HeadPath HeadDecide.
From Front Require HeadDecision HeadExact.
From Bridge Require Bare Chronology Release.
From Live Require Metadata Suspend.
From Peel Require Strip Lookup Relay Pending Value Residual Stable.
From Zeta Require Sweep Head Factor Reflect.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Lemma ordinary k env n a : Residual.view (Sweep.table k env) n=Some a ->
  Relay.ordinary env n.
Proof.
  unfold Residual.view.
  destruct (read (Strip.erase (Sweep.table k env)) n) as [[| |u]|] eqn:get;try discriminate.
  - intro. right. apply (@Head.miss k). now apply Lookup.absent.
  - intro. apply (proj1 (Lookup.terminal (Sweep.table k env) n)) in get.
    destruct (@HeadStep.held _ _ get) as (i & ty & hint & hit).
    left. exact (ex_intro _ i (ex_intro _ ty (ex_intro _ hint
      (ex_intro _ None (@Head.hold k env n i ty hint hit))))).
  - destruct (Suspend.peek (Strip.erase (Sweep.table k env)) n) as [y|] eqn:yes;[|discriminate].
    intro. exact (@Head.available k env n _ _ (proj1 (@Lookup.frozen _ _ _ yes))).
Qed.

Section Run.
Variables (k:nat) (mode:reduction_mode) (env:environment) (ps:list name) (g:context).
Local Abbreviation plan := (Sweep.table k env).
Local Abbreviation run e m f := (run_whnf_rounds m (step mode e ps g f)).

Lemma last n a t m f : Residual.view plan n=Some a -> safe t ->
  run env m f (call n t)=run plan m f (call n t).
Proof.
  intro hit. unfold Residual.view in hit.
  destruct (read (Strip.erase plan) n) as [[| |u]|] eqn:get;try discriminate.
  - apply Lookup.absent in get. intro guard.
    destruct m as [|m];[reflexivity|]. change (call n t) with (start false (call n t)).
    cbn [run_whnf_rounds]. rewrite (@HeadStep.miss mode env ps g n t f false (@Head.miss k _ _ get)),
      (@HeadStep.miss mode plan ps g n t f false get). now destruct (enter false f).
  - apply (proj1 (Lookup.terminal plan n)) in get.
    destruct (@HeadStep.held _ _ get) as (i & ty & hint & found).
    intro guard. destruct m as [|m];[reflexivity|].
    change (call n t) with (start false (call n t)). cbn [run_whnf_rounds].
    rewrite (@HeadStep.first mode env ps g n i ty hint None (@Head.hold k _ _ _ _ _ found) f false t guard),
      (@HeadStep.first mode plan ps g n i ty hint None found f false t guard).
    now destruct (enter false f).
  - destruct (Suspend.peek (Strip.erase plan) n) as [y|] eqn:yes;[|discriminate].
    destruct (@Lookup.frozen _ _ _ yes) as [(i & ty & hint & j & b & u & found) fr].
    intros guard. destruct m as [|m];[reflexivity|].
    rewrite (@Head.enter_body mode env ps g k n i ty hint j b u _ m f t found).
    change (run plan (S m) f (call n t)) with (run plan (S m) f (start false (call n t))).
    cbn [run_whnf_rounds].
    rewrite (@Bare.initial mode plan ps g n i ty hint _ found f false t).
    destruct (enter false f),(Bare.hook n t);try reflexivity.
    destruct m as [|m];[reflexivity|].
    exact (eq_trans (@Value.beta mode env ps g m f j b u (Strip.depth plan n) y t fr)
      (eq_sym (@Value.beta mode plan ps g m f j b u (Strip.depth plan n) y t fr))).
Qed.

Lemma return_to e n t h m f : Relay.ordinary e n ->
  run e m f (Pending.defer h (call n t))=
    if h+2<=?f then run e m f (call n t) else Decline OutOfFuel.
Proof.
  intro ok. exact (@Relay.restore mode e ps g m f NameAnon BDefault (EBVar 0)
    h [] [n] t n [] eq_refl ok).
Qed.

Lemma resume n t ds m f alarm : (length ds<m -> Residual.view plan n<>None) -> safe t ->
  Factor.jump mode env ps g plan ds m f (call n t) alarm=
  Pending.jump mode plan ps g ds m f (call n t) alarm.
Proof.
  intros ready guard. destruct alarm;[reflexivity|].
  destruct (lt_dec (length ds) m) as [lt|ge].
  - specialize (ready lt). destruct (Residual.view plan n) as [a|] eqn:view;[|contradiction].
    destruct ds as [|i ds];unfold Factor.jump,Pending.jump.
    + exact (@last n a t m f view guard).
    + destruct (_ && _);[|reflexivity].
      rewrite (@return_to env n t _ _ _ (@ordinary k _ _ _ view)),
        (@return_to plan n t _ _ _ (@Residual.ordinary plan _ _ view)).
      destruct (_<=?_);[eapply last;eassumption|reflexivity].
  - destruct ds as [|i ds];unfold Factor.jump,Pending.jump.
    + destruct m;[reflexivity|cbn in ge;lia].
    + replace (m-length (i::ds)) with 0 by lia. now destruct (_ && _).
Qed.

Theorem rounds w x m f : Chronology.ordered env -> Stable.conclusive plan w m ->
  program g x -> run env m f (wrap w x)=run plan m f (wrap w x).
Proof.
  intros ord ready pg.
  destruct (@Bridge.CostTable.realize (Strip.erase plan) w
    (Lookup.chronological (@Sweep.chronological k env ord))) as (ds & r & hit & _).
  unfold Stable.conclusive in ready. rewrite hit in ready.
  apply HeadDecision.finite_iff in hit as [route _].
  destruct r as [|n t].
  - exact (@Reflect.released k env w ds mode ps g x m f route pg).
  - rewrite (@Factor.raw k mode env ps g w ds _ route m f x),
      (@Pending.raw mode plan ps g w ds _ route m f x).
    apply resume;[exact ready|exact (safe_tail t (Release.local_safe pg))].
Qed.
End Run.

Print Assumptions ordinary.
Print Assumptions last.
Print Assumptions return_to.
Print Assumptions resume.
Print Assumptions rounds.
