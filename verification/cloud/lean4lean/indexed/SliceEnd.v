From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel EagerPolicy WhnfPolicy.
From Joint Require Import Arrows BottomView PrefixMatchAlias ComposeData PickTable ArrowMachine ComposeImage
  MotiveDeclHistory PrefixMatch PrefixMatchBridge PrefixMatchStream.
From Joint Require PickBatch PickRead PickAdmit PickCert PickRun PickTyped PolicyCore.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

From Joint Require Import AppendPickCore.
From Joint Require AppendPickAdmit AppendPickCert AppendPickBatch ComposeAdmit.
From Joint Require AppendPickEnd AutoPriorEval SliceFast SlicePath.

(** The efficient selection itself provides the names for typed
    execution. We need no transport of a certificate across reorderings. *)
Theorem raw f env rs prior a out : SliceFast.run f env rs=Some (prior,a,out) ->
  check_declarations f env rs=Accept out /\
  (forall n d,find_decl n env=Some d -> find_decl n out=Some d) /\
  exists ns old more, prior=firstn (length old) ns /\
    PickRead.accept prior a env=Some old /\ rs=requests ns a old more /\
    PickRead.accept ns a out=Some (more++old) /\
    (chunks env -> certifiable env ->
     exists tr E, certified out tr E /\
      forall G w t n, below (length (more++old)) w ->
      check n out [] (ctx G) (calls ns w (body t)) (paint a)=Accept tt ->
      PickTyped.behavior ns a out (more++old) E G w t).
Proof.
  intro hit. apply SliceFast.selected in hit as [_ [_ admitted]].
  exact (AppendPickEnd.raw admitted).
Qed.

Theorem old f env rs prior a out ns b gs :
  SliceFast.run f env rs=Some (prior,a,out) -> PickRead.accept ns b env=Some gs ->
  PickRead.accept ns b out=Some gs /\
  forall mode ps qs g w x fuel,below (length gs) w -> program g x ->
    whnf_method (checker_mode mode fuel env ps) g (calls ns w x)=
    whnf_method (checker_mode mode fuel out qs) g (calls ns w x).
Proof.
  intro hit. destruct (SliceFast.reference hit) as [order [slow _]].
  exact (@AutoPriorEval.append f env rs order a out ns b gs slow).
Qed.

Print Assumptions raw.
Print Assumptions old.
