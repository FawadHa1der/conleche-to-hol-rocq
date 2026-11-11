(** A checked nested key has exactly the recorded index arity at every
    valuation. This follows from raw telescopes and actual specialization,
    including dependent parameter annotations; no semantic injectivity. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax BlockParts BlockInstall BlockPositivity
  FormerCheckFacts StoredLfpDatum StoredFormerSyntax NestedIndexSyntax TelescopeInstantiationShape LevelCompare.
Import ListNotations.
Unset Implicit Arguments.
Module StoredNestedArity.
Import BlockInstallation BlockPositivity.
Section Arity.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variables(env:Env)(ctx:NestCtx)(cval:Name->(Name->nat)->V)(datum:StoredLfpDatum.Data V).
Hypothesis clause:StoredLfpDatum.Clause C M H datum cval.
Hypothesis syntax:StoredFormerSyntax.Holds env cval datum.
Hypothesis lookup:forall n,ctxFind ctx n=Env_find env n.
Theorem member:forall m,m<StoredLfpDatum.members datum->forall cv caps us args hi ni ty,
  Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps)->
  nestInstType ctx hi(mkNestKey(StoredLfpDatum.member datum m)us args)=ret(ni,ty)->forall psi,
  length args=length(StoredLfpDatum.params datum psi)->ni=length(StoredLfpDatum.indexFields datum m psi).
Proof.
  intros m bound cv caps us args hi ni ty found run psi count.
  destruct(StoredFormerSyntax.telescope env cval datum syntax m bound)
    as[other[info[entry[scoped[closed[declared[support shape]]]]]]].
  rewrite found in entry;inversion entry;subst other info;clear entry.
  destruct(shape psi)as[rawSort[telescope universe]].
  destruct(NestedIndexSyntax.checked _ _ _ _ _ run)as[other[info[s[entry[arity[strip[instantiated[tail[counted rest]]]]]]]]].
  cbn[keyName keyLevels keyArgs]in entry,arity,instantiated.
  rewrite lookup,found in entry;inversion entry;subst other info.
  rewrite telescope,TelescopeInstantiationShape.levels,map_app in instantiated;cbn[instantiateLevels]in instantiated.
  destruct(TelescopeInstantiationShape.specialized args
    (map(instantiateLevels(cv_lparams cv)us)(StoredLfpDatum.ownParams datum m psi))
    (map(instantiateLevels(cv_lparams cv)us)(StoredLfpDatum.indexFields datum m psi))
    (UniverseCompare.subst(cv_lparams cv)us rawSort)ty
    ltac:(rewrite length_map,(StoredLfpDatum.parameter_length C M H datum cval clause m bound);exact count)
    instantiated)as[fields[equal size]].
  rewrite equal,FormerCheckFacts.piBinders_mkPis_sort in counted;cbn[fst]in counted;rewrite counted,size,length_map;reflexivity.
Qed.
End Arity.
End StoredNestedArity.
Print Assumptions StoredNestedArity.member.
