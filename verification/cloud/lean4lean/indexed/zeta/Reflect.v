(** A fully exposed local program agrees at every fuel, for both
    policies. Only the actual checker sees the actual declarations. *)
From Stdlib Require Import List Bool Arith Lia.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy SemanticModel.
From Joint Require Import Arrows WeakHead LabelledProgram ArrowReader ArrowMachine.
From Joint Require PolicyCore ComposeImage.
From Front Require Import HeadScan HeadStep HeadPath HeadDecide.
From Front Require HeadDecision.
From Bridge Require Bare Release.
From Live Require Metadata.
From Peel Require Strip Lookup Relay Pending.
From Zeta Require Sweep Factor.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Section Run.
Variables (mode:reduction_mode) (env:environment) (ps:list name) (g:context).
Local Abbreviation run m f := (run_whnf_rounds m (step mode env ps g f)).

Lemma delayed m f h x : program g x ->
  run (S m) f (Pending.defer h x)=core (f-h) env ps g x.
Proof.
  intro pg. assert (eq:whnf_core_step (checker_mode mode f env ps) f env ps false g
      (Pending.defer h x)=core (f-h) env ps g x).
  { transitivity (PolicyCore.local mode (f-h) env ps g x).
    - exact (@Relay.inside mode env ps g f NameAnon BDefault (EBVar 0) h [] x).
    - now apply PolicyCore.stable. }
  destruct (@core_sound env ps g (f-h) x pg) as [miss|(y & yes & _ & quiet)].
  - rewrite miss in eq |- *. apply run_whnf_rounds_decline.
    unfold step,whnf_round_step. now rewrite eq.
  - rewrite yes in eq |- *. pose proof (quiet_finish quiet eq) as ok.
    unfold step. cbn [run_whnf_rounds]. now rewrite ok.
Qed.

End Run.

Lemma transfer mode env ps g plan ds m f x alarm : program g x ->
  Factor.jump mode env ps g plan ds m f x alarm=Pending.jump mode plan ps g ds m f x alarm.
Proof.
  intro pg. destruct alarm as [i|];[reflexivity|].
  destruct ds as [|k ds];unfold Factor.jump,Pending.jump.
  - destruct m;[reflexivity|].
    refine (eq_trans (@ComposeImage.local mode env ps g (leaf 0) x m f false pg)
      (eq_trans _ (eq_sym (@ComposeImage.local mode plan ps g (leaf 0) x m f false pg)))).
    exact (@PolicyCore.stable NormalReduction env ps plan ps g (S f) x pg).
  - destruct (_ && _);[|reflexivity]. destruct (m-length (k::ds)) as [|q];[reflexivity|].
    rewrite (@delayed mode env ps g q f _ x pg).
    symmetry. transitivity (core (f-Charge.final_depth plan (k::ds)) plan ps g x).
    + apply delayed. exact pg.
    + exact (@PolicyCore.stable NormalReduction plan ps env ps g (f-Charge.final_depth plan (k::ds)) x pg).
Qed.

Theorem released k env w ds mode ps g x m f : path (Sweep.guide k env) w ds [] ->
  program g x ->
  run_whnf_rounds m (step mode env ps g f) (wrap w x)=
  run_whnf_rounds m (step mode (Sweep.table k env) ps g f) (wrap w x).
Proof.
  intros route pg.
  rewrite (@Factor.raw k mode env ps g w ds [] route m f x),
    (@Pending.raw mode (Sweep.table k env) ps g w ds [] route m f x).
  apply transfer. exact pg.
Qed.

Theorem exposed k env w ds mode ps g x fuel :
  decide (Sweep.guide k env) w=Some (ds,[]) -> program g x ->
  whnf_method (checker_mode mode fuel env ps) g (wrap w x)=
  whnf_method (checker_mode mode fuel (Sweep.table k env) ps) g (wrap w x).
Proof.
  intros hit pg. destruct fuel as [|f];[reflexivity|].
  apply HeadDecision.finite_iff in hit as [route _].
  exact (@released k env w ds mode ps g x (whnf_round_limit mode) f route pg).
Qed.

Print Assumptions delayed.
Print Assumptions transfer.
Print Assumptions released.
Print Assumptions exposed.
