(** The bottom interpretation forgets leaf indices. Uniformity therefore
    compares the interpreted shapes. Literal equality of annotations
    would rule out every populated arrow table, including the alias towers. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows BottomWorld BottomView PrefixMatchAlias PrefixMatchBridge
  MotiveDeclHistory SpineInfer SeedGraph.
From Joint Require DLeafSimple ReferenceWhnf SeedDelta.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Definition uniform env a b :=
  forall n s T v, present env n s T v ->
    DLeafSimple.compatible bit T (arr a b) /\ (forall x y,v<>EApp x y).

Fixpoint touches z :=
  match z with
  | seed _=>False
  | named _ s _ _=>ReferenceWhnf.opens s=true
  | call _ u=>touches u
  end.

Lemma strict a b : ~DLeafSimple.compatible bit a (arr a b).
Proof.
  unfold DLeafSimple.compatible. revert b.
  induction a as [i|x ih y _];intros b eq;[discriminate|].
  cbn [DLeafSimple.classify] in eq. injection eq as bad _. exact (ih y bad).
Qed.

(** A named argument would force the common domain to coincide
    with an entire arrow containing that domain. This part uses
    only the type clause of uniformity, independently of opacity. *)
Theorem avoid env tr E G a b r z Y :
  certified env tr E -> uniform env a b -> linked env (length G) (call r z) ->
  VHasType E 0 (telescope G) (view (call r z)) Y -> ~touches (call r z).
Proof.
  intros state uni. revert r Y.
  induction z as [t|n s T u _|q u ih];intros r Y [ins hit] ty touch.
  - exact touch.
  - pose proof (@SeedDelta.argument env tr E G state r (VConst n []) Y ins ty) as arg.
    pose proof (@SeedDelta.constant env tr E G state n s T _ (proj1 hit)) as hdr.
    pose proof (VEnvDeclsWF_to_VEnvWF (history state)) as wf.
    pose proof (safe state) as inj.
    pose proof (valid wf 0 G) as ctx.
    pose proof (proj1 (@rigid E wf inj 0 _ (dom (signature r)) T ctx)
      (VIsDefEq_uniqU wf inj ctx arg hdr)) as eq.
    pose proof (proj1 (uni _ _ _ _ (found_head ins))) as fn.
    pose proof (proj1 (uni _ _ _ _ (proj1 hit))) as name.
    apply (@strict a b). unfold arrow,DLeafSimple.compatible in *.
    cbn [DLeafSimple.classify] in fn. injection fn as dom_eq _.
    now rewrite <-dom_eq,eq,name.
  - exact (ih q _ hit (@SeedDelta.argument env tr E G state r (view (call q u)) Y ins ty) touch).
Qed.

Print Assumptions strict.
Print Assumptions avoid.
