(** Admission and checking, exact operational thresholds and direct
    semantics. The replacement can be any labelled local program over
    a telescope. The theorem explicitly tests its type. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy WhnfPolicy
  SemanticModel DeclarativeTyping TypingLemmas StrongTyping PatternConfluence
  EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows WeakHead LabelledProgram ArrowMachine
  BottomWorld BottomView BottomSelf PrefixMatchBridge SeedTower ComposeData ComposeTable.
From Joint Require BottomProgram BottomCheck ComposeCert ComposeAdmit ComposePublic
  SpineInfer SpineType DLeafSimple.
From Front Require HeadDecide.
From Bridge Require Chronology Double.
From Count Require Typed.
From Slots Require Policy.
From Relay Require Graph GraphCert GraphTrace GraphRun.
Import ComposeCert (invoke).
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Lemma back a w t :
  SpineInfer.readback (edges a w) t=invoke w (labelled B t).
Proof. induction w as [|i w ih];[reflexivity|]. exact (f_equal (VApp (VConst (index i) [])) ih). Qed.

Section Depth.
Variable k:nat.

Lemma underlying a gs tr E G w t :
  certified (Graph.rows k a gs) tr E ->
  VHasType E 0 (telescope G) (invoke w (labelled B t)) (A a) ->
  VHasType E 0 (telescope G) (labelled B t) (A a).
Proof.
  intro state. pose proof (VEnvDeclsWF_to_VEnvWF (history state)) as wf.
  induction w as [|i w ih];[trivial|]. intro ty. apply ih.
  pose proof (@GraphCert.necessary k a gs tr E state G (i::w) _ (ex_intro _ _ ty)) as ok.
  pose proof (@SpineType.lookup _ tr E G _ state (@Graph.found k a gs _ ok)) as heads.
  rewrite <-(@back a) in ty|-*.
  exact (@SpineType.argument E wf (safe state) 0 G (edge a i) (edges a w) t
    (Forall_inv heads) (ex_intro _ _ ty)).
Qed.

Definition executes a gs G w t f :=
  exists e, check_declarations f [] (Graph.inputs k a gs)=Accept e /\
     check f e [] (ctx G) (calls w (body t)) (paint a)=Accept tt.
Definition charge a gs G w t :=
  Nat.max (ComposeAdmit.limit a gs) (BottomCheck.price (SpineInfer.cost (edges a w) G t) a).

Theorem correspondence a gs G w t f :
  executes a gs G w t f <->
  charge a gs G w t<=f /\
  exists tr E,certified (Graph.rows k a gs) tr E /\
    VHasType E 0 (telescope G) (invoke w (labelled B t)) (A a).
Proof.
  unfold executes,charge. rewrite Nat.max_lub_iff. split.
  - intros [e [batch query]]. apply Graph.public in batch as [ok [le ->]].
    pose proof (@Graph.bounded k _ _ _ _ (@Chronology.checked _ _ _ _ _ _ _ query)) as vis.
    destruct (proj2 (GraphCert.cert k a gs) ok) as (tr & E & state).
    rewrite (spine a),(@SpineType.checking _ tr E state _ G t a f
      (@Graph.found k a gs _ vis)),back in query.
    split;[tauto|exists tr,E;tauto].
  - intros [[le fee] (tr & E & state & ty)]. exists (Graph.rows k a gs).
    pose proof (@GraphCert.necessary k a gs tr E state G w _ (ex_intro _ _ ty)) as vis.
    split.
    + rewrite Graph.public. split;[apply GraphCert.cert with (k:=k) (a:=a);now exists tr,E|auto].
    + rewrite (spine a),(@SpineType.checking _ tr E state _ G t a f
        (@Graph.found k a gs _ vis)),back. auto.
Qed.

Theorem exact a gs G w t f :
  executes a gs G w t f <->
  valid gs /\ below (length gs) w /\ charge a gs G w t<=f /\
  typed (DLeafSimple.compatible bit) G t a.
Proof.
  rewrite correspondence. split.
  - intros [le (tr & E & state & ty)].
    split;[apply GraphCert.cert with (k:=k) (a:=a);now exists tr,E|].
    split;[exact (@GraphCert.necessary k a gs tr E state G w _ (ex_intro _ _ ty))|].
    split;[assumption|].
    apply (@BottomProgram.exact_type E (VEnvDeclsWF_to_VEnvWF (history state)) (safe state) 0 G t a).
    exact (@underlying a gs tr E G w t state ty).
  - intros [ok [vis [le ty]]]. split;[exact le|].
    destruct (proj2 (GraphCert.cert k a gs) ok) as (tr & E & state). exists tr,E.
    split;[exact state|]. apply (@GraphCert.checked k a gs tr E state G w _ vis).
    exact (@BottomProgram.sound E (VEnvDeclsWF_to_VEnvWF (history state)) 0 G t a ty).
Qed.

Theorem source_trace a gs G w t f :
  executes a gs G w t f <->
  charge a gs G w t<=f /\
  exists tr E,certified (Graph.rows k a gs) tr E /\
    GraphTrace.trace k a gs E G (pay (scores gs) w)
       (invoke w (labelled B t)) (labelled B t).
Proof.
  rewrite correspondence. split;intros [le (tr & E & state & h)];
    split;[assumption|exists tr,E|assumption|exists tr,E];split;try assumption.
  - pose proof (@GraphCert.necessary k a gs tr E state G w _ (ex_intro _ _ h)) as vis.
    exact (@GraphTrace.path k a gs E G tr state w _ vis (@underlying a gs tr E G w t state h)).
  - exact (VIsDefEq_refl_l (GraphTrace.equation h)).
Qed.

Definition site b gs w f:=
  check_declarations f [] (Graph.inputs k (D b) gs)=Accept (Graph.rows k (D b) gs) /\
  check f (Graph.rows k (D b) gs) [] empty_context (calls w (body (ident b))) (paint (D b))=Accept tt.

Lemma identity b gs w f : site b gs w f <->
  ComposePublic.charge b gs w<=f /\
  exists tr E,certified (Graph.rows k (D b) gs) tr E /\
    VHasType E 0 [] (invoke w (Typed.identity b)) (A (D b)).
Proof. unfold site,Typed.identity. rewrite Graph.site,GraphCert.program. tauto. Qed.

Theorem word gs w : valid gs -> below (length gs) w ->
  let d:=pay (scores gs) w in
  exists ds,length ds=d /\ forall b,let env:=Graph.rows k (D b) gs in
    Double.arity env 0 /\ HeadDecide.decide (GraphRun.guide k (D b) gs) (map index w)=Some (ds,[]) /\
    (forall f,site b gs w f <-> ComposePublic.charge b gs w<=f) /\
    (exists tr E,certified env tr E /\
      GraphTrace.trace k (D b) gs E [] d (invoke w (Typed.identity b)) (Typed.identity b)) /\
    (forall mode f,whnf_method (checker_mode mode f env []) empty_context
      (calls w (body (ident b)))=
      if (GraphRun.fee k d<=?f) && (d<?whnf_round_limit mode)
      then Accept (body (ident b)) else Decline OutOfFuel).
Proof.
  intros ok vis d. destruct (@GraphRun.path k gs w ok vis) as (ds & len & all).
  exists ds. split;[exact len|]. intro b. cbv zeta.
  split;[apply GraphRun.hidden|]. split;[apply all|].
  split;[intro f;unfold site;rewrite Graph.site;tauto|]. split.
  - destruct (proj2 (GraphCert.cert k (D b) gs) ok) as (tr & E & state).
    exists tr,E. split;[exact state|].
    exact (@GraphTrace.path k (D b) gs E [] tr state w _ vis
      (@ComposeCert.identity E [] b (VEnvDeclsWF_to_VEnvWF (history state)))).
  - intros mode f. rewrite <-Policy.external. unfold d. rewrite <-len. now apply GraphRun.evaluate.
Qed.
End Depth.

Print Assumptions back.
Print Assumptions underlying.
Print Assumptions correspondence.
Print Assumptions exact.
Print Assumptions source_trace.
Print Assumptions identity.
Print Assumptions word.
