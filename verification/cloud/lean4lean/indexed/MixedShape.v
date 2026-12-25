(** Projection preserves the grammar of selected old names and raw
    requests when the combined titles are distinct. The first-hit
    dependency list is unchanged even for unrelated declarations. *)
From Stdlib Require Import List.
From LeanPort Require Import Syntax Checker Declarations.
From Joint Require Import PickTable.
From Joint Require NeutralRaw AppendPickBatch SliceRaw SliceDemand MixedOld MixedNew.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.

Theorem iff_project p a env rs :
  NeutralRaw.grammar p a env rs <->
  separate (NeutralRaw.names p rs) /\
    AppendPickBatch.grammar p a (MixedOld.project env) (map MixedNew.project rs).
Proof.
  rewrite SliceRaw.raw,MixedNew.titles. unfold NeutralRaw.grammar.
  split.
  - intros [sep (xs & more & len & see & source & scope)].
    split;[exact sep|]. split.
    + apply (proj1 (@MixedOld.old p a env rs sep)). now exists xs.
    + apply (proj1 (@MixedNew.batch p a rs xs len)). now exists more.
  - intros [sep [old formed]].
    destruct (proj2 (@MixedOld.old p a env rs sep) old) as (xs & len & see).
    destruct (proj2 (@MixedNew.batch p a rs xs len) formed) as (more & source & scope).
    split;[exact sep|]. now exists xs,more.
Qed.

Lemma deps env x :
  SliceDemand.deps (MixedOld.project env) x=SliceDemand.deps env x.
Proof.
  unfold SliceDemand.deps. rewrite MixedOld.find.
  destruct (find_decl x env) as [d|];[|reflexivity].
  cbn [option_map]. destruct (MixedOld.shape d) as [->|(n & dom & cod & ->)];reflexivity.
Qed.

Print Assumptions iff_project.
Print Assumptions deps.
