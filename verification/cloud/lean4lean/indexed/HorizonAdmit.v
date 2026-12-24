(** The executable criterion for one program, including assumptions,
    fresh names and arbitrary hints. No premise about body scope. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import BodyChecks SwitchKey ArrowReader ShapeBase DLeafAlgebra
  DLeafSimple DLeafDecide DLeafMachine Arrows AtomView AtomCost AtomAdmit.
From Joint Require LimitDecl LimitGate CrossBase ShapeCompare ShapeFrontSort
  ShapeCrossMiss MotiveUnder AtomCompare AtomMiss AtomInfer AtomCheck
  AtomBridge AtomProof AtomCongruence AtomEquality AtomPrice AtomRaw AtomDecision.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require HorizonBase HorizonLazy.
From Joint Require HorizonTag.
From Joint Require HorizonReverse.
From Joint Require HorizonCompare.
From Joint Require HorizonInfer.
From LeanPort Require Import Primitives.
From Joint Require Import PrefixMatchAlias PrefixMatchBridge PrefixMatchStream
  LabelledProgram CallReader MotiveDeclHistory Universal AfterBase AfterWorld
  AfterProgram AfterHistory AfterBatch.
From Joint Require GateAdmit AfterRunReserved.

Definition input (i:item) :=
  submit (mode i) (key i) [] (paint (label i) (header i)) (body (label i) (term i)).

Definition enough (f:nat) (i:item) :=
  (match mode i with assumption => 2 | _ => budget (label i) (mode i) (term i) (header i) end)<=f.

Lemma ordinary f env n ps ty t : name_mem n reserved_names=false ->
  classify_primitive f env n ps ty t = Accept None.
Proof.
  intro safe.
  assert (blocked : name_mem n reserved_names=true -> False) by congruence.
  unfold name_mem in blocked. rewrite existsb_exists in blocked.
  unfold classify_primitive,primitive_lookup. fold AfterRunReserved.fixed.
  destruct (find _ _) as [op|] eqn:hit.
  - apply find_some in hit as [_ eq]. exfalso. apply blocked.
    exists (primitive_name op). split;[|exact eq].
    destruct op;repeat (first [left;reflexivity | right]).
  - destruct (name_mem n AfterRunReserved.fixed) eqn:p;[|reflexivity].
    exfalso. apply blocked. unfold name_mem in p.
    apply existsb_exists in p as (m & mem & test). exists m. split;[|exact test].
    unfold AfterRunReserved.fixed in mem. cbn [In] in mem.
    repeat destruct mem as [<-|mem];try contradiction;repeat (first [left;reflexivity|right]).
Qed.

Section Transport.
Variable e : environment.
Hypothesis live : find_decl LimitDecl.nameB e = Some LimitGate.indB.

Variable bit : nat -> bool.

Lemma head n a f :
  check_header f e n [] (paint bit a) =
  match find_decl n e with
  | Some _ => Reject DuplicateDeclaration
  | None => if 2 <=? f then Accept tt else Decline OutOfFuel
  end.
Proof.
  unfold check_header. rewrite (GateAdmit.scope_of_read (read_header bit a)),
    HorizonBase.header by exact live.
  destruct (find_decl n e);[reflexivity|].
  destruct f as [|[|k]];try reflexivity. cbn [Nat.leb Syntax.bind].
  change (whnf (S (S k)) e [] empty_context (ESort (univ (shape a)))) with
    (whnf_method (checker (S (S k)) e []) empty_context (ESort (univ (shape a)))).
  now rewrite CrossBase.whnf_sort by apply ShapeFrontSort.checked.
Qed.

Lemma prop a f : check_proposition f e [] (paint bit a)=
  if floor theorem a <=? f then Accept tt else Decline OutOfFuel.
Proof.
  unfold check_proposition,floor. rewrite HorizonBase.header by exact live.
  destruct f as [|[|k]].
  - destruct (Nat.leb_spec (Nat.max 2 (right_depth (shape a))) 0);[lia|reflexivity].
  - destruct (Nat.leb_spec (Nat.max 2 (right_depth (shape a))) 1);[lia|reflexivity].
  - cbn [Nat.leb Syntax.bind]. unfold whnf. cbn [core_supported].
    rewrite CrossBase.whnf_sort by apply ShapeFrontSort.checked.
    cbn [Syntax.bind]. rewrite AtomAdmit.zero.
    destruct (Nat.leb_spec (right_depth (shape a)) (S (S k))),
      (Nat.leb_spec (Nat.max 2 (right_depth (shape a))) (S (S k)));try lia;reflexivity.
Qed.

Lemma value n s t a f : name_mem n reserved_names=false -> s<>assumption ->
  admit f e (submit s n [] (paint bit a) (body bit t)) =
  match find_decl n e with
  | Some _ => Reject DuplicateDeclaration
  | None =>
    if floor s a <=? f then
      if Syntax.scoped 0 (body bit t)
      then (_ <- check f ds [] empty_context (body bit t) (paint bit a) ;;
            Accept (add bit e n s t a))
      else Reject MalformedDeclaration
    else Decline OutOfFuel
  end.
Proof.
  intros safe val.
  pose proof (@HorizonInfer.checking e live bit [] t a f) as checked.
  cbn [context_of] in checked.
  destruct s;[contradiction| | |];unfold submit,admit,checked_constant;
    rewrite ?safe,!head,?prop,checked;try rewrite ordinary by exact safe.
  all: destruct (find_decl n e);[reflexivity|].
  all: unfold floor;destruct (Nat.leb_spec 2 f);
    try destruct (Nat.leb_spec (Nat.max 2 (right_depth (shape a))) f);try lia;
    destruct (Syntax.scoped 0 (body bit t));reflexivity.
Qed.

Lemma value_ok n s t a f out : name_mem n reserved_names=false -> s<>assumption ->
  (admit f e (submit s n [] (paint bit a) (body bit t))=Accept out <->
    find_decl n e=None /\ DLeafDecide.synth bit [] t=Some (classify bit a) /\
    budget bit s t a<=f /\ out=add bit e n s t a).
Proof.
  intros safe val. rewrite (@value n s t a f safe val).
  destruct (find_decl n e);[split;[discriminate|intros [bad _];discriminate]|].
  destruct (Syntax.scoped 0 (body bit t)) eqn:sc.
  - assert (check_ok : check f ds [] empty_context (body bit t) (paint bit a)=Accept tt <->
      AtomCheck.price bit (analyze bit [] t) a<=f /\
      DLeafDecide.synth bit [] t=Some (classify bit a))
      by exact (@AtomCheck.accepted bit [] t a f).
    unfold budget. rewrite Nat.max_lub_iff.
    destruct (Nat.leb_spec (floor s a) f);[|split;[discriminate|intros [_ [_ [[bad _] _]]];lia]].
    destruct (check f ds [] empty_context (body bit t) (paint bit a)) as [[]|err|d] in check_ok |- *;
      cbn [Syntax.bind];intuition (try congruence);subst;reflexivity.
  - split;[destruct (floor s a <=? f);discriminate|].
    intros [_ [src _]]. pose proof (DLeafMachine.scope (AtomProof.of_synth src)) as ok.
    pose proof (GateAdmit.scope_of_read (@AtomAdmit.read_body bit t ok)) as good. congruence.
Qed.

Theorem local_accepted n s t a f out :
  name_mem n reserved_names=false ->
  (admit f e (submit s n [] (paint bit a) (body bit t)) = Accept out <->
   find_decl n e=None /\ (s=assumption \/ DLeafDecide.synth bit [] t=Some (classify bit a)) /\
   (match s with assumption => 2 | _ => budget bit s t a end)<=f /\ out=add bit e n s t a).
Proof.
  intros safe. destruct s.
  2-4: rewrite value_ok by (exact safe || discriminate);intuition discriminate.
  - unfold submit,admit,checked_constant. rewrite safe,head.
    destruct (find_decl n e);[split;[discriminate|intros [bad _];discriminate]|].
    destruct (Nat.leb_spec 2 f).
    + split;[intro ok;injection ok as <-;auto|intros [_ [_ [_ ->]]];reflexivity].
    + split;[discriminate|intros [_ [_ [bad _]]];lia].
Qed.
End Transport.

Theorem accepted e (i:item) f out :
  find_decl LimitDecl.nameB e=Some LimitGate.indB ->
  name_mem (key i) reserved_names=false ->
  (admit f e (input i) = Accept out <->
     find_decl (key i) e=None /\ good i /\ enough f i /\ out=put e i).
Proof.
  intros live safe. exact (@local_accepted e live (label i) (key i) (mode i) (term i) (header i) f out safe).
Qed.

Print Assumptions ordinary.
Print Assumptions head.
Print Assumptions prop.
Print Assumptions value.
Print Assumptions value_ok.
Print Assumptions accepted.
