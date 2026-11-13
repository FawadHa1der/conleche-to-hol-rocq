(** The exact motive bound is typed from fitted canonical index arguments.
    Stored index grading discharges tuple projection in all universes. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockParts BlockInstall BlockRecursor HoleMono TupleTower UnionRec StoredLfpDatum StoredClassFamily
  SourceTargetClasses SourceCanonicalClasses SourceClassPoint GeneratedCallData GeneratedClassMinor StoredIndexProjection.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedClassBound.
Import BlockInstallation BlockRecursors.
Section Bound.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(own:StoredLfpDatum.Data V)(blocks:list(StoredLfpDatum.Data V))
  (cval:Name->(Name->nat)->V)(env:Env)(p:InductiveBlocks.BlockShape)(rows:list SourceTargetClasses.Row)
  (g:ClassGen)(rd:ClassRead)(phi:Name->nat)(base:nat->V)(xs:list V).
Local Abbreviation datum:=(SourceCanonicalClasses.datum own blocks env rows).
Local Abbreviation psi:=(SourceCanonicalClasses.levels env rows phi).
Local Abbreviation member:=(SourceCanonicalClasses.member own blocks env p rows).
Local Abbreviation frame:=(SourceCanonicalClasses.frame C M H cval env p rows phi base xs).
Local Abbreviation indices:=(SourceCanonicalClasses.indices C M H own blocks cval env p rows phi base xs).
Local Abbreviation carrier:=(SourceCanonicalClasses.carrier C M H own blocks cval env p rows phi base xs).
Local Abbreviation point:=(SourceClassPoint.point C M own blocks env p rows phi).
Local Abbreviation bound:=(GeneratedClassMinor.boundAt C M H own blocks env p rows g rd phi xs).
Definition indexFit c is:=HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues(datum c))
  (StoredLfpDatum.frozenEnv(datum c))(psi c)(frame c)(StoredLfpDatum.indexFields(datum c)(member c)(psi c))is.
Hypothesis stored:forall c,c<length rows->StoredLfpDatum.Clause C M H(datum c)cval.
Hypothesis members:forall c,c<length rows->member c<StoredLfpDatum.width(datum c).
Hypothesis parameters:forall c,c<length rows->StoredLfpDatum.ParameterSat C M H(datum c)(psi c)(frame c).
Theorem at_point:forall c is major,c<length rows->indexFit c is->
  bound(UnionRecursion.tagged C M c(point c is)major)=
    SpineModel.apps(GeneratedClassMinor.motiveValue C M g rd xs c)(is++[major]).
Proof.
  intros c is major cb fit;rewrite GeneratedClassMinor.bound_tagged;unfold GeneratedClassMinor.motive,GeneratedClassMinor.arity,SourceClassPoint.point.
  rewrite(StoredIndexProjection.fitted C M H(datum c)cval(stored c cb)(psi c)(frame c)(member c)is(parameters c cb)(members c cb)fit).
  reflexivity.
Qed.
Theorem typed:forall level,
  (forall c is major,c<length rows->indexFit c is->P.mem C major(P.app C M(carrier c)(point c is))->
    P.mem C(SpineModel.apps(GeneratedClassMinor.motiveValue C M g rd xs c)(is++[major]))(typeU level))->
  forall z,P.mem C z(UnionRecursion.unionSet C M(length rows)indices carrier)->P.mem C(bound z)(typeU level).
Proof.
  intros level motiveTyped z inside.
  destruct(proj1(UnionRecursion.mem_unionSet C M H _ _ _ _)inside)as[c[cb[t[index[major[element ->]]]]]].
  destruct(StoredClassFamily.index_member C M H _ _ _ _ _ c t index)as[guard indexStored].
  destruct(StoredIndexProjection.member C M H(datum c)cval(stored c cb)(psi c)(frame c)(member c)t
    (parameters c cb)(members c cb)indexStored)as[fit same].
  set(is:=TupleTowers.projList C M(length(StoredLfpDatum.indexFields(datum c)(member c)(psi c)))t)in *.
  change(t=point c is)in same.
  rewrite same in element|-*;rewrite at_point by assumption;exact(motiveTyped c is major cb fit element).
Qed.
Theorem target:forall q fs args,
  GeneratedCallData.callee q<length rows->
  indexFit(GeneratedCallData.callee q)
    (map(interp cval env phi(GeneratedCallData.valuation base xs fs args))(GeneratedCallData.indices q))->
  bound(GeneratedCallData.targetValue C M H cval env phi point base q xs fs args)=
    SpineModel.apps(GeneratedClassMinor.motiveValue C M g rd xs(GeneratedCallData.callee q))
      (map(interp cval env phi(GeneratedCallData.valuation base xs fs args))(GeneratedCallData.indices q)++
       [interp cval env phi(GeneratedCallData.valuation base xs fs args)(GeneratedCallData.applied q)]).
Proof. intros;apply at_point;assumption. Qed.
End Bound.
End GeneratedClassBound.
Print Assumptions GeneratedClassBound.typed.
