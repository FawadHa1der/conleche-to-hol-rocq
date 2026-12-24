(** Reserved names are excluded by successful admission itself.
    Safe definitions deserve separate attention. They reach primitive
    classification, but no painted arrow tree passes a primitive's
    signature test, even with arbitrary fuel. *)
From Stdlib Require Import List Arith Bool Lia Sorting.Permutation.
From LeanPort Require Import Syntax Checker Primitives Declarations SemanticModel
  DeclarativeTyping TypingLemmas PatternConfluence EnvDeclTheory.
From Joint Require Import LimitDecl LimitGate PrefixMatchRead PrefixMatch
  PrefixMatchBridge PrefixMatchAlias PrefixMatchStream Arrows AtomView AtomAdmit
  MotiveDeclHistory AfterBase AfterHistory AfterBatch.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require Generated.

Definition simple_domain d :=
  d=core_nat \/ d=primitive_list_char \/
  d=primitive_arrow primitive_bool (primitive_arrow primitive_bool primitive_bool).

Lemma first op : exists d b, primitive_signature op=primitive_arrow d b /\ simple_domain d.
Proof.
  destruct op; eexists; eexists; split; try reflexivity; unfold simple_domain;auto.
Qed.

Lemma apart bit a d : simple_domain d -> expr_eqb (paint bit a) d=false.
Proof.
  intros [->|[->| ->]];destruct a as [i|[j|x y] z];reflexivity.
Qed.

Theorem incompatible bit a op f :
  primitive_check_signature f (paint bit a) (primitive_signature op) <> Accept tt.
Proof.
  destruct (first op) as (d & b & sig & ok). rewrite sig.
  destruct f as [|[|f]],a as [i|x y];try discriminate.
  cbn [paint primitive_arrow primitive_check_signature].
  assert (clean : primitive_consume_mdata (S f) (paint bit x)=Accept (paint bit x))
    by (destruct x;reflexivity).
  rewrite clean. cbn [Syntax.bind]. rewrite (apart bit x ok). discriminate.
Qed.

Definition fixed := [core_nat_name;core_zero_name;core_succ_name;
  core_bool_name;core_false_name;core_true_name].

Lemma exhausted n :
  primitive_lookup n=None -> name_mem n fixed=false -> name_mem n reserved_names=false.
Proof.
  intros none absent. unfold name_mem. apply Bool.not_true_is_false.
  rewrite existsb_exists. intros (m & mem & eq). apply name_eqb_eq in eq. subst m.
  assert (all : forallb (fun k => match primitive_lookup k with
    | Some _ => true | None => name_mem k fixed end) reserved_names=true) by reflexivity.
  rewrite forallb_forall in all. specialize (all n mem). rewrite none,absent in all. discriminate.
Qed.

Theorem classify f env n ps bit a t r :
  classify_primitive f env n ps (paint bit a) t=Accept r ->
  name_mem n reserved_names=false.
Proof.
  unfold classify_primitive. destruct (primitive_lookup n) as [op|] eqn:lookup.
  - intro ok. exfalso.
    apply Generated.accepted_bind in ok as [_ [_ ok]].
    apply Generated.accepted_bind in ok as [_ [_ ok]].
    apply Generated.accepted_bind in ok as [[] [bad _]].
    exact (incompatible bad).
  - fold fixed. destruct (name_mem n fixed) eqn:e;[discriminate|].
    intro. exact (@exhausted n lookup e).
Qed.

Theorem necessary f env s n ps bit a t out :
  admit f env (submit s n ps (paint bit a) t)=Accept out ->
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

Print Assumptions incompatible.
Print Assumptions exhausted.
Print Assumptions classify.
Print Assumptions necessary.
