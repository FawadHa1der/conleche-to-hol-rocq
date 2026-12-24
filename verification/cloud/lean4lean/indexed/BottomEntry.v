(** Admission in any executable environment. Even at a primitive name
    with the right arity, none of these annotations matches the required
    signature. A missing name alone therefore does not suffice. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Checker Universes Declarations EagerPolicy
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import ShapeBase ArrowReader DLeafSimple DLeafAlgebra Arrows BottomWorld.
From Joint Require AtomView CrossBase AtomProof DLeafDecide BottomLevel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Import BottomView.
From Joint Require ShapeCrossMiss.
From Joint Require BottomCross BottomCompare.
From Joint Require Import AtomCost.
From Joint Require Import BottomCost.
From Joint Require BottomInfer.
From LeanPort Require Import Primitives.
From Joint Require Import PrefixMatchAlias PrefixMatchBridge PrefixMatchStream
  LabelledProgram CallReader MotiveDeclHistory Universal DLeafMachine.
From Joint Require BottomCheck GateAdmit.
From Joint Require Import BottomAdmit.
From Joint Require Generated AfterRunReserved HorizonAdmit.

Lemma apart a d : AfterRunReserved.simple_domain d -> expr_eqb (paint a) d=false.
Proof.
  intros [->|[->| ->]];destruct a as [i|[j|x y] z];reflexivity.
Qed.

Theorem incompatible a op f :
  primitive_check_signature f (paint a) (primitive_signature op) <> Accept tt.
Proof.
  destruct (AfterRunReserved.first op) as (d & b & sig & ok). rewrite sig.
  destruct f as [|[|f]],a as [i|x y];try discriminate.
  1: destruct ok as [->|[->| ->]];discriminate.
  cbn [paint primitive_arrow primitive_check_signature].
  assert (clean : primitive_consume_mdata (S f) (paint x)=Accept (paint x))
    by (destruct x;reflexivity).
  rewrite clean. cbn [Syntax.bind]. rewrite (apart x ok). discriminate.
Qed.

Theorem classify f env n ps a t r :
  classify_primitive f env n ps (paint a) t=Accept r ->
  name_mem n reserved_names=false.
Proof.
  unfold classify_primitive. destruct (primitive_lookup n) as [op|] eqn:lookup.
  - intro ok. exfalso.
    apply Generated.accepted_bind in ok as [_ [_ ok]].
    apply Generated.accepted_bind in ok as [_ [_ ok]].
    apply Generated.accepted_bind in ok as [[] [bad _]].
    exact (incompatible bad).
  - fold AfterRunReserved.fixed. destruct (name_mem n AfterRunReserved.fixed) eqn:e;[discriminate|].
    intro. exact (@AfterRunReserved.exhausted n lookup e).
Qed.

Theorem necessary f env s n ps a t out :
  admit f env (submit s n ps (paint a) t)=Accept out ->
  name_mem n reserved_names=false.
Proof.
  destruct s;cbn [admit submit].
  1,3,4: destruct (name_mem n reserved_names);[discriminate|reflexivity].
  intro ok. apply Generated.accepted_bind in ok as [_ [_ ok]].
  apply Generated.accepted_bind in ok as [_ [_ ok]].
  apply Generated.accepted_bind in ok as [_ [_ ok]].
  apply Generated.accepted_bind in ok as [r [hit _]].
  exact (classify hit).
Qed.

Section Transport.
Variable e : environment.

Lemma head n a f :
  check_header f e n [] (paint a) =
  match find_decl n e with
  | Some _ => Reject DuplicateDeclaration
  | None => if 2 <=? f then Accept tt else Decline OutOfFuel
  end.
Proof.
  unfold check_header. rewrite (GateAdmit.scope_of_read (read_header a)),
    BottomCheck.header.
  destruct (find_decl n e);[reflexivity|].
  destruct f as [|[|k]];try reflexivity. cbn [Nat.leb Syntax.bind].
  change (whnf (S (S k)) e [] empty_context (ESort (BottomLevel.rank a))) with
    (whnf_method (checker (S (S k)) e []) empty_context (ESort (BottomLevel.rank a))).
  now rewrite CrossBase.whnf_sort by apply BottomLevel.checked.
Qed.

Lemma prop a f : check_proposition f e [] (paint a)=
  if floor theorem a <=? f then Accept tt else Decline OutOfFuel.
Proof.
  unfold check_proposition,floor. rewrite BottomCheck.header.
  destruct f as [|[|k]].
  - destruct (Nat.leb_spec (Nat.max 2 (S (right_depth (AtomView.shape a)))) 0);[lia|reflexivity].
  - destruct (Nat.leb_spec (Nat.max 2 (S (right_depth (AtomView.shape a)))) 1);[lia|reflexivity].
  - cbn [Nat.leb Syntax.bind]. unfold whnf. cbn [core_supported].
    rewrite CrossBase.whnf_sort by apply BottomLevel.checked.
    cbn [Syntax.bind]. rewrite BottomLevel.zero.
    destruct (Nat.leb_spec (S (right_depth (AtomView.shape a))) (S (S k))),
      (Nat.leb_spec (Nat.max 2 (S (right_depth (AtomView.shape a)))) (S (S k)));try lia;reflexivity.
Qed.

Lemma value n s t a f : name_mem n reserved_names=false -> s<>assumption ->
  admit f e (submit s n [] (paint a) (body t)) =
  match find_decl n e with
  | Some _ => Reject DuplicateDeclaration
  | None =>
    if floor s a <=? f then
      if Syntax.scoped 0 (body t)
      then (_ <- check f e [] empty_context (body t) (paint a) ;;
            Accept (add e n s t a))
      else Reject MalformedDeclaration
    else Decline OutOfFuel
  end.
Proof.
  intros safe val.
  destruct s;[contradiction| | |];unfold submit,admit,checked_constant;
    rewrite ?safe,!head,?prop;try rewrite HorizonAdmit.ordinary by exact safe.
  all: destruct (find_decl n e);[reflexivity|].
  all: unfold floor;destruct (Nat.leb_spec 2 f);
    try destruct (Nat.leb_spec (Nat.max 2 (S (right_depth (AtomView.shape a)))) f);try lia;
    destruct (Syntax.scoped 0 (body t));reflexivity.
Qed.

Lemma value_ok n s t a f out : name_mem n reserved_names=false -> s<>assumption ->
  (admit f e (submit s n [] (paint a) (body t))=Accept out <->
    find_decl n e=None /\ DLeafDecide.synth bit [] t=Some (DLeafSimple.classify bit a) /\
    budget s t a<=f /\ out=add e n s t a).
Proof.
  intros safe val. rewrite (@value n s t a f safe val).
  destruct (find_decl n e);[split;[discriminate|intros [bad _];discriminate]|].
  destruct (Syntax.scoped 0 (body t)) eqn:sc.
  - assert (check_ok : check f e [] empty_context (body t) (paint a)=Accept tt <->
      BottomCheck.price (BottomCost.analyze [] t) a<=f /\
      DLeafDecide.synth bit [] t=Some (DLeafSimple.classify bit a))
      by exact (@BottomCheck.accepted e [] t a f).
    unfold budget. rewrite Nat.max_lub_iff.
    destruct (Nat.leb_spec (floor s a) f);[|split;[discriminate|intros [_ [_ [[bad _] _]]];lia]].
    destruct (check f e [] empty_context (body t) (paint a)) as [[]|err|d] in check_ok |- *;
      cbn [Syntax.bind];intuition (try congruence);subst;reflexivity.
  - split;[destruct (floor s a <=? f);discriminate|].
    intros [_ [src _]]. pose proof (DLeafMachine.scope (AtomProof.of_synth src)) as ok.
    pose proof (GateAdmit.scope_of_read (@BottomAdmit.read_body t ok)) as good. congruence.
Qed.

Theorem local_accepted n s t a f out :
  name_mem n reserved_names=false ->
  (admit f e (submit s n [] (paint a) (body t)) = Accept out <->
   find_decl n e=None /\ (s=assumption \/ DLeafDecide.synth bit [] t=Some (DLeafSimple.classify bit a)) /\
   (match s with assumption => 2 | _ => budget s t a end)<=f /\ out=add e n s t a).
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

Theorem accepted e n s t a f out :
  admit f e (input n s t a)=Accept out <->
  name_mem n reserved_names=false /\ find_decl n e=None /\
  (s=assumption \/ DLeafDecide.synth bit [] t=Some (DLeafSimple.classify bit a)) /\
  cost s t a<=f /\ out=add e n s t a.
Proof.
  unfold input,cost. split.
  - intro ok. pose proof (necessary ok) as free. split;[assumption|].
    exact (proj1 (@local_accepted e n s t a f out free) ok).
  - intros [free rest]. exact (proj2 (@local_accepted e n s t a f out free) rest).
Qed.

Print Assumptions incompatible.
Print Assumptions necessary.
Print Assumptions head.
Print Assumptions prop.
Print Assumptions value.
Print Assumptions value_ok.
Print Assumptions accepted.
