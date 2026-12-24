(** Admission of a heterogeneous spine as an actual declaration.
    Only the referenced signatures are assumed here. Neither
    freshness, scoping nor successful body checking is a premise. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas SubstTheory StrongTyping
  PatternConfluence EnvDeclTheory InjectivityPreservation.
From Joint Require Import Arrows StratChain Universal WeakHead LabelledProgram
  CallReader ArrowReader ArrowMachine.
From Joint Require DLeafSimple DLeafDecide DLeafMachine DLeafRealize SafeBeta.
From Joint Require Import BottomWorld PrefixMatchAlias BottomView AtomCost BottomCost.
From Joint Require AtomView BottomProgram BottomAdmit BottomCompare BottomInfer
  BottomCheck BottomPublic CrossBase ReferenceInfer ReferencePublic.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import PrefixMatchReplay PrefixMatchRead PrefixMatch PrefixMatchBridge
  PrefixMatchStream MotiveDeclHistory SpineInfer.
From LeanPort Require Import Primitives.
From Joint Require BottomEntry HorizonAdmit GateAdmit DLeafMachine AtomProof
  SpineType LimitGate BottomHistory.

Definition extend e m s es t c := entry s m [] (paint c) (term es t)::e.
Definition request m s es t c := submit s m [] (paint c) (term es t).
Definition charge s es t c :=
  Nat.max (BottomAdmit.floor s c) (BottomCheck.price (cost es [] t) c).
Definition fits es t c := BottomCheck.decision (cost es [] t) c=Accept tt.

Lemma reads es t : Arrows.scoped 0 t ->
  CallReader.read [] 0 (term es t)=Some (readback es t).
Proof.
  intro sc. induction es as [|e es ih];[now apply BottomAdmit.read_body|].
  cbn [term readback ReferenceInfer.ref CallReader.read]. now rewrite ih.
Qed.

Lemma scope es t v : CallReader.read [] 0 (term es t)=Some v -> Arrows.scoped 0 t.
Proof.
  revert v. induction es as [|e es ih];intros v ok.
  - exact (DLeafMachine.read_scope ok).
  - cbn [term ReferenceInfer.ref CallReader.read] in ok.
    destruct (CallReader.read [] 0 (term es t)) as [x|] eqn:eq;[exact (ih x eq_refl)|discriminate].
Qed.

Lemma local_scope es t a : snd (cost es [] t)=returns a -> Arrows.scoped 0 t.
Proof.
  revert a. induction es as [|e es ih];intros a ok.
  - assert (synth:DLeafDecide.synth bit [] t=Some (DLeafSimple.classify bit a)).
    { rewrite <-BottomCost.source. cbn [cost] in ok. unfold meaning. now rewrite ok. }
    exact (DLeafMachine.scope (AtomProof.of_synth synth)).
  - apply SpineType.success in ok as [_ [x [hit _]]]. exact (ih x hit).
Qed.

Lemma closed es t c : fits es t c -> Arrows.scoped 0 t.
Proof.
  unfold fits,BottomCheck.decision. destruct (snd (cost es [] t)) as [a|e] eqn:eq;
    [intro;exact (@local_scope es t a eq)|discriminate].
Qed.

Lemma value env m s es t c f : name_mem m reserved_names=false -> s<>assumption ->
  admit f env (request m s es t c) =
  match find_decl m env with
  | Some _ => Reject DuplicateDeclaration
  | None =>
    if BottomAdmit.floor s c<=?f then
      if Syntax.scoped 0 (term es t)
      then (_ <- check f env [] empty_context (term es t) (paint c) ;;
            Accept (extend env m s es t c))
      else Reject MalformedDeclaration
    else Decline OutOfFuel
  end.
Proof.
  intros safe val.
  destruct s;[contradiction| | |];unfold request,submit,admit,checked_constant;
    rewrite ?safe,!BottomEntry.head,?BottomEntry.prop;try rewrite HorizonAdmit.ordinary by exact safe.
  all: destruct (find_decl m env);[reflexivity|].
  all: unfold BottomAdmit.floor;destruct (Nat.leb_spec 2 f);
    try destruct (Nat.leb_spec (Nat.max 2 (S (ShapeBase.right_depth (AtomView.shape c)))) f);try lia;
    destruct (Syntax.scoped 0 (term es t));reflexivity.
Qed.

Lemma local_check env es t c f : Forall (found env) es ->
  (check f env [] empty_context (term es t) (paint c)=Accept tt <->
   BottomCheck.price (cost es [] t) c<=f /\ fits es t c).
Proof.
  intro hit. change empty_context with (ctx []). rewrite SpineInfer.checking by assumption.
  unfold fits. destruct (Nat.leb_spec (BottomCheck.price (cost es [] t) c) f);
    [tauto|split;[discriminate|intros [bad _];lia]].
Qed.

Theorem admission env m s es t c f out : Forall (found env) es -> s<>assumption ->
  (admit f env (request m s es t c)=Accept out <->
   name_mem m reserved_names=false /\ find_decl m env=None /\ fits es t c /\
   charge s es t c<=f /\ out=extend env m s es t c).
Proof.
  intros hit val. destruct (name_mem m reserved_names) eqn:free.
  { split;[intro yes;pose proof (BottomEntry.necessary yes);congruence|intros [bad _];discriminate]. }
  rewrite (@value env m s es t c f free val).
  destruct (find_decl m env);[split;[discriminate|intros [_ [bad _]];discriminate]|].
  destruct (Syntax.scoped 0 (term es t)) eqn:sc.
  - pose proof (@local_check env es t c f hit) as ok. unfold charge. rewrite Nat.max_lub_iff.
    destruct (Nat.leb_spec (BottomAdmit.floor s c) f);[|split;[discriminate|intros (_ & _ & _ & [bad _] & _);lia]].
    destruct (check f env [] empty_context (term es t) (paint c)) as [[]|err|d] in ok |- *;
      cbn [Syntax.bind];intuition (try congruence);subst;reflexivity.
  - split;[destruct (BottomAdmit.floor s c <=? f);discriminate|].
    intros [_ [_ [src _]]].
    pose proof (GateAdmit.scope_of_read (@reads es t (closed src))). congruence.
Qed.

Print Assumptions reads.
Print Assumptions scope.
Print Assumptions local_scope.
Print Assumptions closed.
Print Assumptions value.
Print Assumptions local_check.
Print Assumptions admission.
