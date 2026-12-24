(** Equal raw observations at all fuels, different public and declarative
    languages. The restriction on observations is essential. For example
    inspecting the bare declaration M would expose the annotation. *)
From Stdlib Require Import List Arith Bool Lia NArith.
From LeanPort Require Import Syntax Checker Declarations EagerPolicy WhnfPolicy
  Primitives SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows BottomWorld BottomView BottomSelf PrefixMatchAlias
  BottomCompare BottomSelfRaw PrefixMatchBridge MotiveDeclHistory.
From Joint Require BottomAdmit BottomEntry BottomHistory BottomSelfBill BottomSelfPublic
  BottomRepair BottomCheck BottomDecision CrossBase ReferenceInfer ReferenceWhnf SpineInfer.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

From Joint Require Import SpineTrap SpineTrapWords.
From Joint Require SpineEqual SpineTrapProbe SpineTrapLanguage.
Import SpineTrapLanguage.

Definition allowed (good:bool) w := good=true \/ ~ In M w.
Lemma characterization good w : ok good w=true <-> allowed good w.
Proof.
  unfold ok,allowed. rewrite orb_true_iff,forallb_forall.
  split.
  - intros [e|h];[now left|right]. intro m. discriminate (h M m).
  - intros [e|h];[now left|right]. intros [| |] hit;try reflexivity. contradiction.
Qed.

Definition label b w := SpineInfer.readback (path b true w) (ident b).
Lemma common b good w :
  SpineInfer.readback (path b good w) (ident b)=label b w.
Proof.
  unfold label. induction w as [|i w ih];[reflexivity|].
  unfold path in *. cbn [map SpineInfer.readback]. now rewrite ih.
Qed.

Theorem declarative b good w tr E : certified (table b good) tr E ->
  (VIsDefEqU E 0 [] (label b w) (label b []) <-> allowed good w).
Proof.
  intro state. rewrite <-characterization,<-language.
  rewrite <- (syntax b good w).
  change empty_context with (ctx []).
  change (body (ident b)) with (SpineInfer.term [] (ident b)).
  setoid_rewrite (@SpineEqual.equality (table b good) tr E state [] _ (ident b) [] (ident b) _
    (resolves b good w) (Forall_nil _)).
  rewrite common. split.
  - intro eq. eexists. split;[apply Nat.le_refl|exact eq].
  - intros [f [_ eq]]. exact eq.
Qed.

Definition reached env :=
  certifiable env /\ exists fuel xs, check_declarations fuel [] xs=Accept env.
Lemma tables b good : reached (table b good).
Proof.
  split;[apply certified_table|].
  exists (setup b good),(inputs b good). apply run,Nat.le_refl.
Qed.

Definition accepts env b w :=
  exists f, check_defeq f env [] empty_context (word w b) (body (ident b))=Accept tt.

Theorem separation b :
  exists p q, reached p /\ reached q /\ SpineTrapProbe.equivalent p q /\
    forall w, accepts p b w /\ (accepts q b w <-> ~ In M w).
Proof.
  exists (table b true),(table b false). split;[apply tables|].
  split;[apply tables|]. split;[apply SpineTrapProbe.profiles|].
  intro w. unfold accepts. rewrite !language,!characterization. unfold allowed.
  split;[now left|]. split;[intros [abs|no];[discriminate|assumption]|now right].
Qed.

(** At any word containing M, an exact predictor on all reached
    tables cannot be invariant under these observations. *)
Theorem obstruction b w : In M w ->
  ~ exists P:environment->Prop,
    (forall p q, reached p -> reached q -> SpineTrapProbe.equivalent p q ->
      (P p <-> P q)) /\
    (forall p, reached p -> (P p <-> accepts p b w)).
Proof.
  intros hit [P [invariant exactness]].
  destruct (separation b) as [p [q [rp [rq [obs all]]]]].
  destruct (all w) as [yes no].
  apply (proj1 no);[|exact hit].
  apply (exactness q rq),(invariant p q rp rq obs),(exactness p rp),yes.
Qed.

Print Assumptions characterization.
Print Assumptions common.
Print Assumptions declarative.
Print Assumptions tables.
Print Assumptions separation.
Print Assumptions obstruction.
