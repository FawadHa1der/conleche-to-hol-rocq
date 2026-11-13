(** Outside classes are covered by their actually executed seed nodes.
    The node relation uses the executable matcher at any later class
    environment; syntactic reflexivity discharges its callbacks. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  NestedPosDeriv SourcePosTree SourceNodeRuns SourceNodeMatch ClassTableSelection
  ClassSeedNodeCoverage SeedClassMatch.
Import ListNotations.
Unset Implicit Arguments.
Module ClassSeedCoverage.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck NestedPositivity.
Theorem checked:forall ops env ctx holes ms forests,
  nestHoles ctx=Some holes->length(ctxParams ctx)=ctxNumParams ctx->
  (forall i,i<ctxNumParams ctx->exists ty,nth_error(ctxParams ctx)i=Some(EFVar i ty))->
  Forall(fun m=>majorOpeners m=ctxParams ctx /\
    Forall(fun x=>bvarBound x=0 /\fvarRange x<=ctxNumParams ctx)(majorArgs m))ms->
  Forall2(fun q trees=>PosD ops env ctx(seed(fst q))trees)(classSeeds ctx holes ms)forests->
  forall envC p tys table out,classesNfs ops envC p tys table ms=ret out->
  forall major,In major out->majorMember major=None->forall roots,
  exists t,In t(SourcePosTree.forest(roots++concat forests)) /\
    SourceNodeRuns.Runs ops env ctx t /\SourceNodeMatch.Matches ops envC p tys ctx major t /\
    SourcePosTree.occurrence t=[] /\SourcePosTree.ancestor t=[].
Proof.
  intros ops env ctx holes ms forests holesRun count parameters scoped seeds envC p tys table out classes major inside outside roots.
  destruct(ClassTableSelection.origin ops envC p tys table ms out classes major inside)as[original[entries[member ->]]].
  destruct(proj1(Forall_forall _ _)scoped original member)as[openers argsScope].
  destruct(ClassSeedNodeCoverage.covered ops env ctx holes ms forests seeds original member outside roots)
    as[t[reached[key[occ[anc run]]]]].
  exists t;split;[exact reached|split;[exact run|split;[|split;assumption]]].
  split;[exact outside|split].
  - pose proof(proj1(proj2 run))as inGroup;rewrite key in inGroup;exact inGroup.
  - cbn[majorOpeners majorLevels majorArgs majorWithNfs];rewrite key,occ.
    exact(SeedClassMatch.checked ctx holes holesRun count parameters ops envC p tys original openers argsScope).
Qed.
End ClassSeedCoverage.
Print Assumptions ClassSeedCoverage.checked.
