(** From actual batch success and a certified prior table to a
    certified extension and typed execution. The caller still has to
    supply the old certificate and check its intended call. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations SemanticModel
  DeclarativeTyping TypingLemmas StrongTyping PatternConfluence EnvDeclTheory
  InjectivityPreservation EagerPolicy WhnfPolicy.
From Joint Require Import Arrows LabelledProgram CallReader BottomWorld BottomView
  PrefixMatchAlias PrefixMatch PrefixMatchBridge PrefixMatchStream MotiveDeclHistory
  SeedTower ComposeData PickTable PickCert NeutralRead NeutralCost NeutralAdmit NeutralBatch.
From Joint Require BottomAdmit BottomHistory ComposeCert NeutralTyped PickEquation
  NeutralRun AppendPickCore.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Section Ext.
Variables (ns:list name) (a:Arrows.tree) (env:environment) (old:rows).

Lemma single tail xs o : visible ns a tail xs -> bound (length xs) o ->
  find_decl (at_name ns (length xs)) tail=None ->
  certifiable tail -> certifiable (put ns a (length xs) o::tail).
Proof.
  intros vis ok fresh (tr & E & state). destruct o as [w|].
  - apply (proj2 (certificate_iff state fresh (BottomAdmit.read_header (D a))
      (read_value ns a w) (s:=exposed) ltac:(discriminate))).
    unfold fn,D. rewrite fork. pose proof (VEnvDeclsWF_to_VEnvWF (history state)) as wf.
    apply (VHasType_lam (formed wf 0 [] a)).
    apply (@NeutralTyped.typed ns a tail tr E state [a] w _ (@found ns a tail xs w vis ok)).
    apply ComposeCert.variable.
  - exact (@BottomHistory.assume tail tr E state _ (var 0) (D a) fresh).
Qed.

Lemma extend more : separate ns -> ready ns a env old -> length (more++old)<=length ns ->
  ordered old more -> certifiable env -> certifiable (install ns a env old more).
Proof.
  intros sep start. induction more as [|o xs ih];[now intros|].
  cbn [List.app length]. intros len [ok good] base.
  destruct (@after ns a env old xs sep start ltac:(lia) good) as [vis clear].
  apply (@single _ _ _ vis ok (clear _ (le_n _) len)). apply ih;auto;lia.
Qed.

Lemma pieces more : chunks env -> chunks (install ns a env old more).
Proof. intro parts. induction more as [|[w|] xs ih];[exact parts|now apply constant_ok|now apply constant_ok]. Qed.

Definition behavior out E G w t d r :=
  PickEquation.trace ns a out E G d (invoke ns w (labelled B t)) (invoke ns r (labelled B t)) /\
  NeutralTyped.prices ns a out G w t r /\
  (forall mode f,
    whnf_method (checker_mode mode (S f) out []) (ctx G) (calls ns w (body t))=
    NeutralRun.result_at ns out [] (ctx G) (body t) d r (whnf_round_limit mode) f) /\
  forall f,whnf (S f) out [] (ctx G) (calls ns w (body t))=
    NeutralRun.result_at ns out [] (ctx G) (body t) d r normal_whnf_rounds f.

Theorem public more f out : separate ns -> visible ns a env old ->
  length (more++old)=length ns -> Forall (bound (length ns)) more ->
  check_declarations f env (requests ns a old more)=Accept out ->
  (forall n d,find_decl n env=Some d -> find_decl n out=Some d) /\
  accept ns a out=Some (more++old) /\
  (chunks env -> certifiable env ->
   exists tr E,certified out tr E /\ chunks out /\
     forall G w t n d r,below (length ns) w -> plan (costs (more++old)) w=(d,r) ->
       check n out [] (ctx G) (calls ns w (body t)) (paint a)=Accept tt ->
       behavior out E G w t d r).
Proof.
  intros sep vis len bounded yes.
  pose proof (@selected ns a env old more f out sep vis len bounded yes) as read.
  split;[intros n d hit;exact (@persistence ns a env old more f out n d yes hit)|].
  split;[exact read|]. intros parts base.
  apply (@NeutralBatch.public ns a env old more f out sep vis len bounded) in yes as [fresh [_ [ok [_ ->]]]].
  destruct (@extend more sep (conj vis fresh) ltac:(lia) ok base) as (tr & E & state).
  exists tr,E. split;[exact state|]. split;[exact (pieces more parts)|].
  intros G w t n d r valid plan' check'. rewrite <-len in valid.
  exact (@NeutralTyped.checked ns a _ tr E G (pieces more parts) state _ w d r t n read valid plan' check').
Qed.
End Ext.

Print Assumptions single.
Print Assumptions extend.
Print Assumptions pieces.
Print Assumptions public.
