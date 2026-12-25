(** The checked behavior theorem after removing both read-time
    parameters, plus the exact boundary of recognizer failure. *)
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

From Joint Require AutoPrior AutoPriorFuel AppendPickEnd.

Theorem raw f env rs prior a out : AutoPrior.auto f env rs=Some (prior,a,out) ->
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
Proof. intro hit. exact (AppendPickEnd.raw (AutoPrior.sound hit)). Qed.

Theorem excluded f env rs out :
  check_declarations f env rs=Accept out -> AutoPrior.auto f env rs=None ->
  (~exists ns a,AppendPickBatch.grammar ns a env rs) /\
  forall g,AutoPrior.auto g env rs=None.
Proof.
  intros yes no.
  assert (none:~exists ns a,AppendPickBatch.grammar ns a env rs).
  { intro some. destruct (proj2 (AutoPrior.exact f env rs out) (conj some yes))
      as (ns & a & hit). congruence. }
  split;[assumption|]. intro g.
  destruct (AutoPrior.auto g env rs) as [[[names b] result]|] eqn:found;[|reflexivity].
  exfalso. apply none. exact (proj1 (proj1 (AutoPrior.exact g env rs result)
    (ex_intro _ names (ex_intro _ b found)))).
Qed.

Print Assumptions raw.
Print Assumptions excluded.
