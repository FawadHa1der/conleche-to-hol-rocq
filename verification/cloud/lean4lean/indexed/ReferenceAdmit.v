(** Admission of a declaration which actually uses an earlier name.
    No source assumption on the argument or on the stored value. *)
(** A complete synthesis test at the original bottom interpretation.
    Bottom itself is a product, but its domain is a sort. A translated
    argument can only have a type convertible to a product. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker SemanticModel DeclarativeTyping TypingLemmas
  SubstTheory StrongTyping PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows StratChain Universal WeakHead LabelledProgram
  CallReader ArrowReader ArrowMachine.
From Joint Require DLeafSimple DLeafDecide DLeafMachine DLeafRealize SafeBeta.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import BottomWorld.

From Joint Require BottomProgram BottomAdmit BottomCompare BottomSelf BottomView.
From Joint Require Import PrefixMatchReplay PrefixMatchRead PrefixMatch PrefixMatchBridge
  PrefixMatchStream PrefixMatchAlias MotiveDeclHistory.
From Joint Require PrefixMatchInst BottomBatch BottomRun AfterBatch.

From Joint Require Import ReferenceType.
From Joint Require ReferenceInfer BottomCost BottomCheck BottomPublic AtomCost.
From LeanPort Require Import Primitives Declarations.

From Joint Require Import BottomView AtomCost BottomCost.
From Joint Require ReferenceHistory.

From Joint Require Import ReferencePublic BottomAdmit.
From Joint Require BottomEntry HorizonAdmit GateAdmit DLeafMachine AtomProof.

Definition extend e m s n t a := entry s m [] (paint a) (call n t)::e.

Lemma read_call n t : Arrows.scoped 0 t ->
  CallReader.read [] 0 (call n t)=Some (invoke n t).
Proof.
  intro sc. unfold call,ReferenceInfer.ref. cbn [CallReader.read].
  rewrite (BottomAdmit.read_body sc). reflexivity.
Qed.

Section Admission.
Variable e:environment.
Variable n:name.

Lemma value m s t a f : name_mem m reserved_names=false -> s<>assumption ->
  admit f e (submit s m [] (paint a) (call n t)) =
  match find_decl m e with
  | Some _ => Reject DuplicateDeclaration
  | None =>
    if floor s a <=? f then
      if Syntax.scoped 0 (call n t)
      then (_ <- check f e [] empty_context (call n t) (paint a) ;;
            Accept (extend e m s n t a))
      else Reject MalformedDeclaration
    else Decline OutOfFuel
  end.
Proof.
  intros safe val.
  destruct s;[contradiction| | |];unfold submit,admit,checked_constant;
    rewrite ?safe,!BottomEntry.head,?BottomEntry.prop;try rewrite HorizonAdmit.ordinary by exact safe.
  all: destruct (find_decl m e);[reflexivity|].
  all: unfold floor;destruct (Nat.leb_spec 2 f);
    try destruct (Nat.leb_spec (Nat.max 2 (S (ShapeBase.right_depth (AtomView.shape a)))) f);try lia;
    destruct (Syntax.scoped 0 (call n t));reflexivity.
Qed.

Variables (r:style) (a b:Arrows.tree) (v:expr).
Hypothesis hit : find_decl n e=Some (entry r n [] (paint (arr a b)) v).

Definition charge s t c :=
  Nat.max (floor s c) (BottomCheck.price (sample_at a b [] t) c).

Lemma local_check t c f :
  check f e [] empty_context (call n t) (paint c)=Accept tt <->
  BottomCheck.price (sample_at a b [] t) c<=f /\
  matches [] t a /\ BottomCompare.same b c=true.
Proof.
  change empty_context with (ctx []). rewrite (@check_result e n r a b v hit [] t c f).
  cbv zeta. rewrite <-(@checked a b [] t c).
  destruct (Nat.leb_spec (BottomCheck.price (sample_at a b [] t) c) f);
    [tauto|split;[discriminate|intros [bad _];lia]].
Qed.

Theorem admission m s t c f out : s<>assumption ->
  (admit f e (submit s m [] (paint c) (call n t))=Accept out <->
   name_mem m reserved_names=false /\ find_decl m e=None /\
   matches [] t a /\ BottomCompare.same b c=true /\
   charge s t c<=f /\ out=extend e m s n t c).
Proof.
  intro val. destruct (name_mem m reserved_names) eqn:free.
  { split;[intro yes;pose proof (BottomEntry.necessary yes);congruence|intros [bad _];discriminate]. }
  rewrite (@value m s t c f free val).
  destruct (find_decl m e);[split;[discriminate|intros [_ [bad _]];discriminate]|].
  destruct (Syntax.scoped 0 (call n t)) eqn:sc.
  - pose proof (local_check t c f) as ok. unfold charge. rewrite Nat.max_lub_iff.
    destruct (Nat.leb_spec (floor s c) f);[|split;[discriminate|intros (_ & _ & _ & _ & [bad _] & _);lia]].
    destruct (check f e [] empty_context (call n t) (paint c)) as [[]|err|d] in ok |- *;
      cbn [Syntax.bind];intuition (try congruence);subst;reflexivity.
  - split;[destruct (floor s c <=? f);discriminate|].
    intros [_ [_ [src _]]]. unfold matches in src.
    pose proof (DLeafMachine.scope (AtomProof.of_synth src)) as ok.
    pose proof (GateAdmit.scope_of_read (@read_call n t ok)) as good. congruence.
Qed.

End Admission.

Print Assumptions read_call.
Print Assumptions value.
Print Assumptions local_check.
Print Assumptions admission.
