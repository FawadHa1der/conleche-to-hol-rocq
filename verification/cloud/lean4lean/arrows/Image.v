(** The typed image is decidable even in the rank-one counterexample.
    Typability on that image, raw reduction, and equality at a
    proposition are three different observations. *)
From Stdlib Require Import List.
From LeanPort Require Import SemanticModel DeclarativeTyping TypingLemmas
  PatternConfluence EnvDeclTheory.
From Joint Require Import Arrows Reduction WeakHead Scope StratChain Spectrum Universal.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Section Image.
Context {E : VEnv} (wf : VEnvWF E) (one : at_number E 1).
Local Abbreviation ctx n := (repeat strat_bottom n).

Theorem typed_image U n e t :
  read_program n e = Some t <->
  render t = e /\ exists T, VHasType E U (ctx n) e T.
Proof.
  rewrite read_program_exact. split.
  - intros [sc <-]. split; [reflexivity|]. exists strat_bottom.
    rewrite <- (app_nil_r (ctx n)).
    exact (@render_bottom E wf one U [] I t n sc).
  - intros [<- [T h]]. split; [|reflexivity].
    assert (wg : VCtxWF E U (ctx n)).
    { rewrite <- (app_nil_r (ctx n)). exact (@prefix_wf E U n [] I). }
    pose proof (VEnvWF_closed wf) as cl.
    pose proof (proj1 (VIsDefEq_closedN cl h (VCtxWF_closed cl wg))) as closed.
    rewrite repeat_length in closed. now apply render_scoped.
Qed.

(** A local preservation statement that does not require the general
    PatternParamsFor hypothesis or an injectivity theorem. *)
Theorem image_preservation U n t pat q P :
  Arrows.scoped n t -> VHasType E U (ctx n) P (VSort VLZero) ->
  VParRedTS E U pat (ctx n) (render t) q ->
  (exists u, read_program n q = Some u) /\ VIsDefEq E U (ctx n) (render t) q P.
Proof.
  intros sc p path. destruct (parallel_scoped sc path) as [u [su <-]].
  split; [exists u; now apply read_render|].
  assert (wg : VCtxWF E U (ctx n)).
  { rewrite <- (app_nil_r (ctx n)). exact (@prefix_wf E U n [] I). }
  assert (all : forall z, Arrows.scoped n z -> VHasType E U (ctx n) (render z) P).
  { intros z sz. apply (prop_cast wf one wg (strat_bottom_typed E U _) p).
    rewrite <- (app_nil_r (ctx n)). exact (@render_bottom E wf one U [] I z n sz). }
  exact (VDF_proofIrrel p (all t sc) (all u su)).
Qed.
End Image.

Print Assumptions typed_image.
Print Assumptions image_preservation.
