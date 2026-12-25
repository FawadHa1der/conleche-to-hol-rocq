(** Relative preservation on the common-bottom image. No injectivity
    assumption on F is needed. The result types quantified below are
    A T for arrow trees T. They need not exhaust the types of a term. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows WeakHead LabelledProgram BottomWorld
  CallReader ArrowReader ArrowMachine.
From Joint Require BottomProgram SafeBeta.
From Canopy Require Cases Under Fixed Machine.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Section Preservation.
Context {F:VEnv} {high:bool} (h:Cases.regime F high) (U:nat).
Let wf:=proj1 h.

Theorem path G t u : VRTClosure labelled_wh t u ->
  forall T,VHasType F U (telescope G) (labelled B t) (A T) ->
    VIsDefEq F U (telescope G) (labelled B t) (labelled B u) (A T).
Proof.
  intros steps T ty. apply (VDF_proofIrrel (formed wf U _ T) ty).
  case_eq high;intro branch.
  - pose proof (@Fixed.scope F U G t wf (ex_intro _ _ ty)) as sc.
    exact (@Cases.all F high h U G u T branch (label_scope_steps sc steps)).
  - pose proof h as low. rewrite branch in low.
    pose proof (proj1 (@Under.exact F wf (proj2 low) U G t T) ty) as source.
    destruct (proj2 low) as (E&wfE&inj&back).
    assert (run:VWHRedS E U vpat_empty (telescope G) (labelled B t) (labelled B u)).
    { rewrite labelled_wh_image. now exists u. }
    pose proof (@SafeBeta.safe_wh_star E wfE inj U _ _ _ _ (valid wfE U G) run
      (@BottomProgram.sound E wfE U G t T source)) as beta.
    exact (@BottomProgram.sound F wf U G u T
      (proj1 (@BottomProgram.exact_type E wfE inj U G u T) (VIsDefEq_refl_r beta))).
Qed.

Theorem head G t y pat T :
  VWHRedS F U pat (telescope G) (labelled B t) y ->
  VHasType F U (telescope G) (labelled B t) (A T) ->
    VIsDefEq F U (telescope G) (labelled B t) y (A T).
Proof.
  rewrite labelled_wh_image. intros (u&steps&<-).
  exact (@path G t u steps T).
Qed.

Theorem preserves G t env ps g f y :
  slots g (length G) ->
  VExprWF F U (telescope G) (labelled B t) ->
  whnf f env ps g (emit bottom t)=Accept y ->
  exists u,y=emit bottom u /\ read ps (length G) y=Some (labelled B u) /\
    (forall T,VHasType F U (telescope G) (labelled B t) (A T) ->
      VIsDefEq F U (telescope G) (labelled B t) (labelled B u) (A T)) /\
    (forall pat,VWHRedS F U pat (telescope G) (labelled B t) (labelled B u) /\
      VWHNF F U pat (telescope G) (labelled B u)).
Proof.
  intros sg typ ok. pose proof (@Fixed.scope F U G t wf typ) as sc.
  destruct (proj1 (result_image env y sg sc (readable ps _)) (ex_intro _ _ ok))
    as (u&steps&->&done).
  exists u. split;[reflexivity|].
  split;[exact (emit_read (readable ps _) (label_scope_steps sc steps))|].
  split;[exact (@path G t u steps)|]. intro pat. split.
  - rewrite labelled_wh_image. now exists u.
  - now apply labelled_whnf.
Qed.

Theorem reader G t T env ps g f y :
  slots g (length G) -> Machine.reads_at F U ps G t T ->
  whnf f env ps g (emit bottom t)=Accept y ->
  exists u,y=emit bottom u /\ read ps (length G) y=Some (labelled B u) /\
    Machine.reads_at F U ps G u T /\
    VIsDefEq F U (telescope G) (labelled B t) (labelled B u) (A T) /\
    forall pat,VWHNF F U pat (telescope G) (labelled B u).
Proof.
  intros sg start ok.
  pose proof (proj1 (@Machine.reader F high h U ps G t T) start) as ty.
  destruct (@preserves G t env ps g f y sg (ex_intro _ _ ty) ok) as (u&eq&parsed&all&reduced).
  pose proof (all T ty) as same.
  exists u. split;[assumption|]. split;[assumption|]. split.
  - exact (proj2 (@Machine.reader F high h U ps G u T) (VIsDefEq_refl_r same)).
  - split;[assumption|]. intro pat. exact (proj2 (reduced pat)).
Qed.
End Preservation.

Print Assumptions path.
Print Assumptions head.
Print Assumptions preserves.
Print Assumptions reader.
