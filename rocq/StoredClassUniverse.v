(** Agreement of the source's preserving universe substitution with the
    valuation used by a stored constant application. The required arity
    comes from the graded application; declared raw syntax justifies
    replacing preserving substitution on the actual result sort. *)
From Stdlib Require Import Lists.List Bool.Bool.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck FormerCheckFacts OpenSyntaxFacts
  StoredLfpDatum StoredFormerSyntax TelescopeInstantiationShape ClassOutsideFacts ClassSeedInputs
  StoredClassTarget.
Import ListNotations.
Unset Implicit Arguments.
Module StoredClassUniverse.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Lemma declared_tail:forall fs tail ks,allLevelParamsDefined ks(InductiveBlocks.mkPis fs tail)=true->
  allLevelParamsDefined ks tail=true.
Proof.
  induction fs;intros tail ks declared;[exact declared|].
  cbn[InductiveBlocks.mkPis allLevelParamsDefined]in declared;apply andb_true_iff in declared as[_ rest];exact(IHfs _ _ rest).
Qed.
Lemma raw_sort:forall env n cv caps ps fs s us args ni out,
  Env_find env n=Some(CIInd cv caps)->
  cv_type cv=InductiveBlocks.mkPis(ps++fs)(ESort s)->length args=length ps->
  targetOutsideInst env n us args=ret(ni,out)->out=UniverseCompare.subst(cv_lparams cv)us s.
Proof.
  intros env n cv caps ps fs s us args ni out found type count run.
  unfold targetOutsideInst in run;rewrite found in run.
  apply bind_ok in run as[ty[instantiated run]];apply unwrap_ok in instantiated.
  rewrite type,TelescopeInstantiationShape.levels,map_app in instantiated;cbn[instantiateLevels]in instantiated.
  destruct(TelescopeInstantiationShape.specialized args(map(instantiateLevels(cv_lparams cv)us)ps)
    (map(instantiateLevels(cv_lparams cv)us)fs)(UniverseCompare.subst(cv_lparams cv)us s)ty
    ltac:(rewrite length_map;exact count)instantiated)as[fields[shape size]].
  rewrite shape,FormerCheckFacts.piBinders_mkPis_sort in run;inversion run;reflexivity.
Qed.
Section Universe.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(cval:Name->(Name->nat)->V)(datum:StoredLfpDatum.Data V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Theorem reading:forall m,m<StoredLfpDatum.members datum->forall cv caps us args ni s,
  Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps)->length us=length(cv_lparams cv)->
  targetOutsideInst env(StoredLfpDatum.member datum m)us args=ret(ni,s)->
  (forall psi,length args=length(StoredLfpDatum.params datum psi))->forall phi,
  Level_eval phi s=StoredLfpDatum.level datum(Level_substFn phi(cv_lparams cv)us).
Proof.
  intros m bound cv caps us args ni s found arity run count phi.
  destruct(StoredFormerSyntax.telescope env cval datum syntax m bound)
    as[other[info[lookup[scoped[closed[declared[supported shape]]]]]]].
  rewrite found in lookup;inversion lookup;subst other info.
  destruct(shape(Level_substFn phi(cv_lparams cv)us))as[sort[type universe]].
  rewrite(raw_sort env _ cv caps _ _ sort us args ni s found type
    ltac:(rewrite(StoredLfpDatum.parameter_length C M H datum cval clause m bound);exact(count _))run).
  rewrite type in declared;apply declared_tail in declared.
  rewrite(OpenSyntaxFacts.levelSubst_defined sort(cv_lparams cv)us(eq_sym arity)declared),Level_eval_subst;exact universe.
Qed.
Theorem target:forall blocks p major member,
  StoredClassTarget.Matches C M H env blocks datum member major->
  ClassOutsideFacts.Holds env p major->majorMember major=None->forall cv caps,
  Env_find env(majorInd major)=Some(CIInd cv caps)->length(majorLevels major)=length(cv_lparams cv)->
  forall phi,StoredLfpDatum.level datum(Level_substFn phi(cv_lparams cv)(majorLevels major))=
    Level_eval phi(InductiveBlocks.bs_resSort p).
Proof.
  intros blocks p major member selected facts none cv caps found arity phi.
  pose proof(StoredClassTarget.bound C M H env blocks datum member major selected)as bound.
  pose proof(StoredClassTarget.name C M H env blocks datum member major selected)as name.
  pose proof(StoredClassTarget.parameters C M H env blocks datum member major selected)as count.
  destruct(proj1 facts none)as[external[nonquot[args container]]].
  destruct(proj2 facts none)as[s[run equal]].
  rewrite <-(reading member bound cv caps(majorLevels major)(majorArgs major)(majorNumIndices major)s
    ltac:(rewrite name;exact found)arity ltac:(rewrite name;exact run)
    ltac:(intro psi;rewrite count;exact args)phi);exact(equal phi).
Qed.
End Universe.
End StoredClassUniverse.
Print Assumptions StoredClassUniverse.reading.
