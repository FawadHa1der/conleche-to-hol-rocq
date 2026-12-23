(** For arbitrary ordinary blocks, successful recursor metadata checks
    can affect acceptance but cannot choose among different output
    environments. Fuel, environment, inductives and constructors are fixed. *)
From Stdlib Require Import List Arith.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping EnvDeclTheory
  PatternConfluence Inductive.
From Joint Require Import Elimination Universal Escape Fixture Fuel Project Boundary.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma accepted_bind {A B} (r:result A) (f:A -> result B) y :
  bind r f = Accept y -> exists x, r = Accept x /\ f x = Accept y.
Proof.
  destruct r as [a| |]; try discriminate. intro h. now exists a.
Qed.

(** All inputs to generation are determined already by the headers
    and constructor list. *)
Theorem prepare_success env types ctors recs p :
  prepare_inductive env types ctors recs = Accept p ->
  exists d ds i specs,
    types = d::ds /\ decl_kind_of d = DInductive i /\
    gather_specs types ctors = Accept specs /\
    p = (decl_params d, ind_num_params i, specs).
Proof.
  destruct types as [|d ds]; [discriminate|]. unfold prepare_inductive.
  destruct (decl_kind_of d) eqn:kind; try discriminate.
  intro h.
  do 3 (apply accepted_bind in h; destruct h as [[] [_ h]]).
  apply accepted_bind in h. destruct h as [specs [g h]].
  apply accepted_bind in h. destruct h as [[] [_ h]].
  injection h as <-. do 4 eexists. repeat split; eassumption.
Qed.

Theorem generated_only fuel env types ctors recs next :
  admit_inductive fuel env types ctors recs = Accept next ->
  exists d ds i specs generated,
    types = d::ds /\ decl_kind_of d = DInductive i /\
    gather_specs types ctors = Accept specs /\
    derive_inductive fuel env (decl_params d) (ind_num_params i) specs = Accept generated /\
    verify_members (types ++ ctors ++ recs) generated = Accept tt /\ next = generated ++ env.
Proof.
  unfold admit_inductive. intro h. apply accepted_bind in h.
  destruct h as [p [prep h]].
  destruct (prepare_success prep) as [d [ds [i [specs [eq [kind [g ->]]]]]]].
  apply accepted_bind in h. destruct h as [[] [_ h]].
  apply accepted_bind in h. destruct h as [generated [build h]].
  apply accepted_bind in h. destruct h as [[] [verify h]].
  injection h as <-. exists d, ds, i, specs, generated. auto 6.
Qed.

Theorem recursor_independence fuel env types ctors recs recs' next next' :
  admit_inductive fuel env types ctors recs = Accept next ->
  admit_inductive fuel env types ctors recs' = Accept next' ->
  next = next'.
Proof.
  intros h h'.
  destruct (generated_only h) as [d [ds [i [sp [g [-> [a [b [c [_ ->]]]]]]]]]].
  destruct (generated_only h') as [f [fs [j [sq [k [e [a' [b' [c' [_ ->]]]]]]]]]].
  injection e as <- <-. assert (i = j) by congruence. assert (sp = sq) by congruence.
  subst j sq. congruence.
Qed.

(** For fixed B,L,R even the amount of fuel can vary. *)
Theorem any_recursors n recs next :
  admit_inductive n [] [indB] [ctorL;ctorR] recs = Accept next ->
  0 < n /\ next = block [] LZero.
Proof.
  intro h. destruct n.
  - destruct (generated_only h) as [d [ds [i [sp [g [e [a [b [c _]]]]]]]]].
    injection e as <- <-. cbn [decl_kind_of indB] in a. injection a as <-.
    assert (sp = [specB]).
    { assert (h' : gather_specs [indB] [ctorL;ctorR] = Accept [specB]) by reflexivity.
      congruence. }
    subst sp. discriminate.
  - split; [apply Nat.lt_0_succ|].
    exact (@recursor_independence (S n) [] [indB] [ctorL;ctorR] recs [recAt LZero]
      next (block [] LZero) h eq_refl).
Qed.

Theorem generated_safe n recs next :
  admit_inductive n [] [indB] [ctorL;ctorR] recs = Accept next ->
  exists d E, project next = Some d /\ VEnvDeclsWF [VDInduct d] E /\
    DefEqInjectivity E /\ ParallelSound E /\ ~ universal_programs E.
Proof.
  intro h. rewrite (proj2 (any_recursors h)).
  exact (@accepted_safe 1 [] LZero (block [] LZero) eq_refl).
Qed.

Print Assumptions accepted_bind.
Print Assumptions prepare_success.
Print Assumptions generated_only.
Print Assumptions recursor_independence.
Print Assumptions any_recursors.
Print Assumptions generated_safe.
