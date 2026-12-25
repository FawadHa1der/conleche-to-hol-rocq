(** An earlier, checked call fixes the dependencies of the trace.
    Replacing its payload by a local program need not preserve typing.
    Use the actual policy budget when testing if the trace is decisive. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy SemanticModel.
From Joint Require Import ArrowMachine BottomView.
From Joint Require PolicyCore BottomRawInfer.
From Front Require Import HeadScan HeadStep HeadPath HeadDecide.
From Front Require HeadDecision HeadPump HeadExact.
From Bridge Require Chronology Release.
From Live Require Probe.
From Peel Require Strip Refine Charge Preserve Residual Expose.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Definition conclusive env w m :=
  match decide (Strip.erase env) w with
  | Some (ds,n::_)=>length ds<m -> Residual.view env n<>None
  | _=>True end.

Theorem normal env w : Chronology.ordered env ->
  (Refine.run env w<>None <-> conclusive env w normal_whnf_rounds).
Proof.
  intro ord. rewrite Refine.fast by exact ord.
  unfold Refine.classify,Probe.classify,conclusive.
  destruct (decide (Strip.erase env) w) as [[ds [|n t]]|].
  - destruct (_<?_);split;[auto|discriminate|auto|discriminate].
  - destruct (Nat.ltb_spec (length ds) normal_whnf_rounds) as [low|high].
    + rewrite Residual.inspect. destruct (Residual.view env n);cbn [option_map].
      * split;intros;discriminate.
      * split;[intros bad;contradiction|intro bad;exfalso;exact (bad low eq_refl)].
    + split;[intros _ bad;exfalso;exact (Nat.lt_irrefl _ (Nat.le_lt_trans _ _ _ high bad))
             |discriminate].
  - split;[auto|discriminate].
Qed.

Lemma exposed env out ds us vs ctx y m d :
  Charge.prior env ds=Charge.prior out ds ->
  Charge.final_depth env ds=Charge.final_depth out ds -> program ctx y ->
  Expose.answer env us ctx y ds m d=Expose.answer out vs ctx y ds m d.
Proof.
  intros pre last pg. destruct ds as [|n ds];unfold Expose.answer.
  - destruct (_<?_);[|reflexivity]. exact (@PolicyCore.stable NormalReduction env us out vs ctx (S d) y pg).
  - rewrite pre,last. destruct (_ && _);[|reflexivity].
    exact (@PolicyCore.stable NormalReduction env us out vs ctx (d-Charge.final_depth out (n::ds)) y pg).
Qed.

Theorem rounds env w h more out :
  Chronology.ordered env -> (forall n,In n w -> Chronology.present env n) ->
  check_declarations h env more=Accept out ->
  forall mode m d us vs ctx y,conclusive env w m -> program ctx y ->
    run_whnf_rounds m (step mode env us ctx d) (wrap w y)=
    run_whnf_rounds m (step mode out vs ctx d) (wrap w y).
Proof.
  intros ord all ok mode m d us vs ctx y ready pg.
  destruct (@Preserve.known env w h more out ord all ok)
    as (ds & r & old & new & high & pre & last & same).
  unfold conclusive in ready. rewrite old in ready.
  apply HeadDecision.finite_iff in old as [one _].
  apply HeadDecision.finite_iff in new as [two _].
  destruct r as [|n t].
  - rewrite (@Expose.rounds mode env us ctx y w ds m d pg one),
      (@Expose.rounds mode out vs ctx y w ds m d pg two). now apply exposed.
  - pose proof (Release.local_safe pg) as guard.
    destruct (lt_dec (length ds) m) as [low|over].
    + destruct (same n ltac:(apply in_or_app;right;now left)) as (fee & rd & pk & _).
      assert (eq:Residual.view env n=Residual.view out n).
      { unfold Residual.view. now rewrite rd,pk. }
      specialize (ready low). destruct (Residual.view env n) as [a|] eqn:view;[|contradiction].
      rewrite (@Residual.rounds mode env us ctx w ds n t a m d y one view guard),
        (@Residual.rounds mode out vs ctx w ds n t a m d y two (eq_sym eq) guard).
      unfold Residual.answer. now rewrite fee,high.
    + apply Nat.nlt_ge in over.
      rewrite (@Residual.spent mode env us ctx m w _ (HeadPump.cut one over) d y guard).
      exact (eq_sym (@Residual.spent mode out vs ctx m w _ (HeadPump.cut two over) d y guard)).
Qed.

Theorem methods f rs env w k ps g x ty mode :
  check_declarations f [] rs=Accept env ->
  check k env ps g (wrap w x) ty=Accept tt -> conclusive env w (whnf_round_limit mode) ->
  forall h more out,check_declarations h env more=Accept out ->
  forall fuel us vs ctx y,program ctx y ->
    whnf_method (checker_mode mode fuel env us) ctx (wrap w y)=
    whnf_method (checker_mode mode fuel out vs) ctx (wrap w y).
Proof.
  intros batch call ready h more out ok [|d] us vs ctx y pg;[reflexivity|].
  pose proof (@Chronology.references _ w x (@Chronology.checked k env ps g _ ty tt call)) as names.
  exact (@rounds env w h more out (@Chronology.chronological f rs env batch)
    names ok mode _ d us vs ctx y ready pg).
Qed.

Theorem checked f rs env w k ps g x ty :
  check_declarations f [] rs=Accept env ->
  check k env ps g (wrap w x) ty=Accept tt -> Refine.run env w<>None ->
  forall h more out,check_declarations h env more=Accept out ->
  forall fuel us vs ctx t,program ctx (body t) ->
    whnf fuel env us ctx (wrap w (body t))=whnf fuel out vs ctx (wrap w (body t)).
Proof.
  intros batch call ready h more out ok [|d] us vs ctx t pg;[reflexivity|].
  apply (proj1 (@normal env w (@Chronology.chronological f rs env batch))) in ready.
  unfold whnf,checker. rewrite !HeadExact.supported,!BottomRawInfer.support.
  exact (@methods f rs env w k ps g x ty NormalReduction batch call ready
    h more out ok (S d) us vs ctx _ pg).
Qed.

Print Assumptions normal.
Print Assumptions exposed.
Print Assumptions rounds.
Print Assumptions methods.
Print Assumptions checked.
