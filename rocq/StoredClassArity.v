(** Outside-class specialization preserves the recorded member's index
    arity. Its payload universe is the source's preserving level
    substitution; individual index universes remain those of the datum. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck FormerCheckFacts
  StoredLfpDatum StoredFormerSyntax TelescopeInstantiationShape.
Import ListNotations.
Unset Implicit Arguments.
Module StoredClassArity.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Section Arity.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(cval:Name->(Name->nat)->V)(datum:StoredLfpDatum.Data V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Theorem instantiated:forall m,m<StoredLfpDatum.members datum->forall cv caps us args ni s,
  Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps)->
  targetOutsideInst env(StoredLfpDatum.member datum m)us args=ret(ni,s)->forall psi,
  length args=length(StoredLfpDatum.params datum psi)->
  ni=length(StoredLfpDatum.indexFields datum m psi) /\
  exists rawSort,s=UniverseCompare.subst(cv_lparams cv)us rawSort /\
    StoredLfpDatum.level datum psi=Level_eval psi rawSort.
Proof.
  intros m bound cv caps us args ni s found run psi count.
  destruct(StoredFormerSyntax.telescope env cval datum syntax m bound)
    as[other[info[lookup[scoped[closed[declared[supported shape]]]]]]].
  rewrite found in lookup;inversion lookup;subst other info.
  destruct(shape psi)as[rawSort[telescope universe]].
  unfold targetOutsideInst in run;rewrite found in run.
  apply bind_ok in run as[ty[instantiated run]];apply unwrap_ok in instantiated.
  rewrite telescope,TelescopeInstantiationShape.levels,map_app in instantiated.
  cbn[instantiateLevels]in instantiated.
  destruct(TelescopeInstantiationShape.specialized args
    (map(instantiateLevels(cv_lparams cv)us)(StoredLfpDatum.ownParams datum m psi))
    (map(instantiateLevels(cv_lparams cv)us)(StoredLfpDatum.indexFields datum m psi))
    (UniverseCompare.subst(cv_lparams cv)us rawSort)ty
    ltac:(rewrite length_map,(StoredLfpDatum.parameter_length C M H datum cval clause m bound);exact count)
    instantiated)as[fields[equal arity]].
  rewrite equal,FormerCheckFacts.piBinders_mkPis_sort in run;inversion run;subst ni s.
  split;[rewrite length_map in arity;exact arity|exists rawSort;split;[reflexivity|symmetry;exact universe]].
Qed.
Theorem universe:forall m,m<StoredLfpDatum.members datum->forall cv caps us args ni s,
  Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps)->
  targetOutsideInst env(StoredLfpDatum.member datum m)us args=ret(ni,s)->
  (forall psi,length args=length(StoredLfpDatum.params datum psi))->forall phi,
  Level_eval phi s=StoredLfpDatum.level datum(UniverseCompare.substFn phi(cv_lparams cv)us).
Proof.
  intros m bound cv caps us args ni s found run count phi.
  destruct(instantiated m bound cv caps us args ni s found run
    (UniverseCompare.substFn phi(cv_lparams cv)us)(count _))
    as[_[rawSort[equal universe]]].
  rewrite equal,UniverseCompare.eval_subst;exact(eq_sym universe).
Qed.
End Arity.
End StoredClassArity.
Print Assumptions StoredClassArity.instantiated.
Print Assumptions StoredClassArity.universe.
