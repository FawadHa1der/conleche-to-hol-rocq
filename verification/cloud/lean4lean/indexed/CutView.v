(** Shared input and output universes. Interpret the same block in
    the marked finite-cut and eventual hierarchies. A missing crossing
    or missing escape suffices for soundness of the corresponding model. *)
From Stdlib Require Import List Arith Lia.
From LeanPort Require Import Syntax SemanticModel DeclarativeTyping TypingLemmas
  StrongTyping PatternConfluence EnvDeclTheory.
From Joint Require Import StratChain StrengthClosed Spectrum SortPath
  Marked MarkedEval MarkedSound ConstantGraph Eventual FibreLevel
  FibreSound FibreBound JoinLevel MultiDecl MultiMark MultiSort FlexDecl
  SharedDecl SharedGraph SharedLevel SharedSearch SharedBounds SharedSpectrum.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.

Lemma cutoff J rs b m ls js : ~ crosses J rs b ->
  forall n v, In (n,v) rs -> follows (marked_sorts b m ls js) (J n) v.
Proof.
  intros no n v mem us.
  destruct (Nat.lt_ge_cases b (vlevel_eval ls (vlevel_inst us (J n)))) as [hi|lo].
  - left. exact (observes_cut hi).
  - right. apply marked_thin. rewrite vlevel_inst_eval in lo |- *.
    apply Nat.nlt_ge. intro hi. exact (no (ex_intro _ n (ex_intro _ v
      (ex_intro _ (map (vlevel_eval ls) us) (conj mem (conj lo hi)))))).
Qed.

Lemma eventual J rs m js : ~ escapes J rs ->
  forall n v, In (n,v) rs -> follows (horizon m js) (J n) v.
Proof.
  intros no n v mem us.
  assert (tr : follows Eventual.L (J n) v).
  { apply bounded_track. intros xs h. apply no. now exists n,v,xs. }
  destruct (tr us) as [x|y]; [left; exact x|right;exact y].
Qed.

Section Model.
Context {J:ranks} {K:width} {rs:list entry} (ok:valid J K rs).
Let E := world J K rs.
Let wf := VEnvDeclsWF_to_VEnvWF (trace ok).

Lemma path_value sorts : Graph.Hierarchy sorts ->
  (forall u t, vlevel_equiv u t -> sorts u = sorts t) ->
  (forall n v, In (n,v) rs -> follows sorts (J n) v) ->
  forall W G A B, cast_path E W G A B ->
  eqv (ConstantGraph.denote sorts (@image sorts J K rs) (fun _ _ => False) A)
      (ConstantGraph.denote sorts (@image sorts J K rs) (fun _ _ => False) B).
Proof.
  intros sem ext tr W G A B path.
  induction path as [A B l h|A B C _ ih _ jh].
  - exact (ConstantGraph.closed_eq sem (@signatures sorts J K rs ok ext)
      (@rules sorts J K rs ok tr) (ex_intro _ _ h)).
  - exact (eqv_trans ih jh).
Qed.

Theorem finite_detection b : ~ crosses J rs b -> detects E b.
Proof.
  intros no W G u v wg p. apply (proj1 (marked_exact b u v)).
  intros m ls js. exact (path_value (marked_hierarchy b m ls js)
    (finite_ext b m ls js) (cutoff m ls js no) p).
Qed.

Theorem limit_detection W G u v : ~ escapes J rs ->
  cast_path E W G (VSort u) (VSort v) -> limit_link u v.
Proof.
  intros no p. apply (proj1 (horizon_exact u v)).
  intros m js. exact (path_value (horizon_sem m js)
    (horizon_ext m js) (eventual m js no) p).
Qed.

Lemma first_failure k :
  (forall b, b < k -> crosses J rs b) \/
  exists b, b < k /\ ~ crosses J rs b /\ at_number E b.
Proof.
  induction k as [|k ih]; [left;lia|].
  destruct ih as [all|[b [l h]]]; [|right;exists b;split;[lia|exact h]].
  destruct (crossb J K rs k) eqn:x.
  - left. intros b le. destruct (Nat.eq_dec b k) as [->|]; [now apply (cross_spec ok)|apply all;lia].
  - right. exists k. split;[lia|]. split.
    + intro h. apply (cross_spec ok) in h. congruence.
    + exact (proj2 (rank_exact ok k) all).
Qed.
End Model.

Print Assumptions cutoff.
Print Assumptions eventual.
Print Assumptions path_value.
Print Assumptions finite_detection.
Print Assumptions limit_detection.
Print Assumptions first_failure.
