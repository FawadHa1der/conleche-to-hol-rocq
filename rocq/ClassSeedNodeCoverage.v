(** Every outside class contributes an actually traversed seed node.
    This remains true after attaching constructor normal forms, and the
    chosen node belongs to the complete root-and-seed positivity forest. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  NestedPosDeriv SourcePosTree SourceNodeRuns ClassTableSelection.
Import ListNotations.
Unset Implicit Arguments.
Module ClassSeedNodeCoverage.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck NestedPositivity.
Lemma seeded:forall ctx holes ms major,In major ms->majorMember major=None->
  In(nestSeedOf ctx holes(majorInd major)(majorLevels major)(majorArgs major)(majorNumParams major))(classSeeds ctx holes ms).
Proof.
  intros ctx holes ms;induction ms as[|m ms IH];intros major inside outside;[contradiction|].
  unfold classSeeds;cbn[filterMap];destruct inside as[<-|inside].
  - rewrite outside;left;reflexivity.
  - specialize(IH major inside outside);destruct(majorMember m);[exact IH|right;exact IH].
Qed.
Lemma selected:forall A B(R:A->B->Prop)xs ys,Forall2 R xs ys->forall x,In x xs->exists y,In y ys /\R x y.
Proof.
  intros A B R xs ys related;induction related;intros a inside;[contradiction|].
  destruct inside as[<-|inside];[exists y;split;[left;reflexivity|exact H]|].
  destruct(IHrelated a inside)as[b[member relation]];exists b;split;[right;exact member|exact relation].
Qed.
Theorem seed_node:forall ops env ctx key trees,PosD ops env ctx(seed key)trees->
  exists t,In t(SourcePosTree.forest trees) /\SourcePosTree.key t=key /\
    SourcePosTree.occurrence t=[] /\SourcePosTree.ancestor t=[] /\SourceNodeRuns.Runs ops env ctx t.
Proof.
  intros ops env ctx key trees run;inversion run;subst.
  exists(node[][](mkNestKey n us ds)grp ts).
  assert(inside:In(node[][](mkNestKey n us ds)grp ts)(SourcePosTree.forest[node[][](mkNestKey n us ds)grp ts])).
  { apply SourcePosTree.root_in;left;reflexivity. }
  split;[exact inside|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
  exact(proj1(Forall_forall _ _)(SourceNodeRuns.derived ops env ctx _ _ run)_ inside).
Qed.
Theorem covered:forall ops env ctx holes ms forests,
  Forall2(fun q trees=>PosD ops env ctx(seed(fst q))trees)(classSeeds ctx holes ms)forests->
  forall major,In major ms->majorMember major=None->forall roots,
  exists t,In t(SourcePosTree.forest(roots++concat forests)) /\
    SourcePosTree.key t=fst(nestSeedOf ctx holes(majorInd major)(majorLevels major)(majorArgs major)(majorNumParams major)) /\
    SourcePosTree.occurrence t=[] /\SourcePosTree.ancestor t=[] /\SourceNodeRuns.Runs ops env ctx t.
Proof.
  intros ops env ctx holes ms forests seeds major inside outside roots.
  destruct(selected _ _ _ _ _ seeds _ (seeded ctx holes ms major inside outside))as[trees[member run]].
  destruct(seed_node ops env ctx _ trees run)as[t[reached rest]].
  exists t;split;[|exact rest].
  unfold SourcePosTree.forest;rewrite flat_map_app;apply in_app_iff;right.
  apply SourcePosTree.in_forest in reached as[r[inTrees inNode]].
  apply in_flat_map;exists r;split;[apply in_concat;exists trees;split;assumption|exact inNode].
Qed.
Theorem classes:forall ops env ctx holes ms forests,
  Forall2(fun q trees=>PosD ops env ctx(seed(fst q))trees)(classSeeds ctx holes ms)forests->
  forall envC p tys table out,classesNfs ops envC p tys table ms=ret out->
  forall major,In major out->majorMember major=None->forall roots,
  exists t,In t(SourcePosTree.forest(roots++concat forests)) /\
    SourcePosTree.key t=fst(nestSeedOf ctx holes(majorInd major)(majorLevels major)(majorArgs major)(majorNumParams major)) /\
    SourcePosTree.occurrence t=[] /\SourcePosTree.ancestor t=[] /\SourceNodeRuns.Runs ops env ctx t.
Proof.
  intros ops env ctx holes ms forests seeds envC p tys table out classes major inside outside roots.
  destruct(ClassTableSelection.origin ops envC p tys table ms out classes major inside)as[original[entries[member ->]]].
  exact(covered ops env ctx holes ms forests seeds original member outside roots).
Qed.
End ClassSeedNodeCoverage.
Print Assumptions ClassSeedNodeCoverage.classes.
