(** Proof-free values for the actual generated class graph. Each class
    curries its own recorded index telescope, followed by its major; the
    outer telescope is the generated prefix in the constructor model. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockParts BlockInstall BlockPositivity BlockRecursor OpenTyping HoleMono HoleFrame FlatTeleAcc
  StoredLfpDatum StoredClassFamily SourceTargetClasses SourceCanonicalClasses SourceClassPoint
  GeneratedCallData NestedClassInd NestedNodeCalls UnionRec GraphRec RecursiveHypothesis TupleTower.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedClassRecursorValue.
Import BlockInstallation BlockPositivity BlockRecursors.
Section Value.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(own:StoredLfpDatum.Data V)(blocks:list(StoredLfpDatum.Data V))
  (cval:Name->(Name->nat)->V)(env:Env)(p:InductiveBlocks.BlockShape)(rows:list SourceTargetClasses.Row)
  (g:ClassGen)(rd:ClassRead)(prefix:list Expr)(phi:Name->nat)(base:nat->V).
Local Abbreviation datum:=(SourceCanonicalClasses.datum own blocks env rows).
Local Abbreviation psi:=(SourceCanonicalClasses.levels env rows phi).
Local Abbreviation member:=(SourceCanonicalClasses.member own blocks env p rows).
Local Abbreviation frame:=(SourceCanonicalClasses.frame C M H cval env p rows phi base).
Local Abbreviation indices:=(SourceCanonicalClasses.indices C M H own blocks cval env p rows phi base).
Local Abbreviation carrier:=(SourceCanonicalClasses.carrier C M H own blocks cval env p rows phi base).
Local Abbreviation injection:=(SourceCanonicalClasses.injection own blocks env p rows phi).
Local Abbreviation fitted:=(SourceCanonicalClasses.fitted C M H own blocks cval env p rows phi base).
Definition point:=SourceClassPoint.point C M own blocks env p rows phi.
Definition universe xs:=UnionRecursion.unionSet C M(length rows)(indices xs)(carrier xs).
Definition decoding xs:=NestedClassInd.Decoded C M(length rows)
  (fun c=>length(majorCtors(SourceTargetClasses.major rows c)))(indices xs)injection(fitted xs).
Definition calls xs:=GeneratedCallData.Calls C M H cval env phi point base(GeneratedCallData.data g rd)xs.
Definition predecessors xs:=NestedNodeCalls.classPredecessors C M(length rows)(indices xs)(carrier xs)(calls xs).
Variables(outLevel:nat)(boundAt:list V->V->V)(stepAt:list V->nat*(nat*list V)->V->V).
Definition recursor xs:=GraphRecursion.recSel C M
  (GraphRecursion.gGraph C M outLevel(universe xs)(decoding xs)(predecessors xs)(boundAt xs)(stepAt xs)).
Definition indexFit xs c is:=HoleMonotonicity.SpineFit(StoredLfpDatum.frozenValues(datum c))
  (StoredLfpDatum.frozenEnv(datum c))(psi c)(frame xs c)(StoredLfpDatum.indexFields(datum c)(member c)(psi c))is.
Definition atPrefix xs c:=MemberHoleFrames.holeFam C M H(StoredLfpDatum.frozenValues(datum c))
  (StoredLfpDatum.frozenEnv(datum c))(psi c)(frame xs c)(StoredLfpDatum.indexFields(datum c)(member c)(psi c))
  (fun is=>lamV(P.app C M(carrier xs c)(point c is))
    (fun x=>recursor xs(UnionRecursion.tagged C M c(point c is)x))).
Definition typeAt xs c:=RecursiveHypothesis.piArgs C M H(StoredLfpDatum.frozenValues(datum c))
  (StoredLfpDatum.frozenEnv(datum c))(psi c)(frame xs c)(StoredLfpDatum.indexFields(datum c)(member c)(psi c))
  (fun is=>piV(P.app C M(carrier xs c)(point c is))
    (fun x=>boundAt xs(UnionRecursion.tagged C M c(point c is)x))).
Definition value c:=MemberHoleFrames.holeFam C M H cval env phi base(FlatTelescopeAccessibility.readFields 0 prefix)
  (fun xs=>atPrefix xs c).
Definition type c:=RecursiveHypothesis.piArgs C M H cval env phi base(FlatTelescopeAccessibility.readFields 0 prefix)
  (fun xs=>typeAt xs c).
Theorem prefix_app:forall c xs,
  HoleMonotonicity.SpineFit cval env phi base(FlatTelescopeAccessibility.readFields 0 prefix)xs->
  SpineModel.apps(value c)xs=atPrefix xs c.
Proof.
  intros c xs fit;unfold value.
  exact(MemberHoleFrames.holeFam_app C M H cval env phi _ base xs(fun values=>atPrefix values c)fit).
Qed.
Theorem atPrefix_app:forall xs c is x,indexFit xs c is->P.mem C x(P.app C M(carrier xs c)(point c is))->
  SpineModel.apps(atPrefix xs c)(is++[x])=recursor xs(UnionRecursion.tagged C M c(point c is)x).
Proof.
  intros xs c is x fit memberValue;unfold atPrefix;rewrite SpineModel.apps_append.
  rewrite(MemberHoleFrames.holeFam_app C M H _ _ _ _ _ is _ fit);cbn[SpineModel.apps].
  exact(@app_lamV V ST(fun z=>recursor xs(UnionRecursion.tagged C M c(point c is)z))_ x memberValue).
Qed.
Theorem full_app:forall c xs is x,
  HoleMonotonicity.SpineFit cval env phi base(FlatTelescopeAccessibility.readFields 0 prefix)xs->
  indexFit xs c is->P.mem C x(P.app C M(carrier xs c)(point c is))->
  SpineModel.apps(value c)(xs++is++[x])=recursor xs(UnionRecursion.tagged C M c(point c is)x).
Proof.
  intros c xs is x prefixFit fit memberValue;rewrite SpineModel.apps_append,prefix_app by exact prefixFit.
  exact(atPrefix_app xs c is x fit memberValue).
Qed.
Theorem index_member:forall xs c is,SourceCanonicalClasses.guard C M H own cval env p rows phi base xs c->
  indexFit xs c is->P.mem C(point c is)(indices xs c).
Proof.
  intros xs c is guarded fit;unfold SourceCanonicalClasses.indices,SourceTargetClasses.indices.
  rewrite(StoredClassFamily.guarded C M H _ _ _ _ _ c guarded).
  apply(TupleTowers.tupW_mem C M H);apply(TupleTowers.fitsS_fields C M H);exact fit.
Qed.
Hypothesis guarded:forall xs,HoleMonotonicity.SpineFit cval env phi base(FlatTelescopeAccessibility.readFields 0 prefix)xs->
  forall c,c<length rows->SourceCanonicalClasses.guard C M H own cval env p rows phi base xs c.
Hypothesis bound_typed:forall xs,HoleMonotonicity.SpineFit cval env phi base(FlatTelescopeAccessibility.readFields 0 prefix)xs->
  forall u,P.mem C u(universe xs)->P.mem C(boundAt xs u)(typeU outLevel).
Hypothesis rec_typed:forall xs,HoleMonotonicity.SpineFit cval env phi base(FlatTelescopeAccessibility.readFields 0 prefix)xs->
  forall u,P.mem C u(universe xs)->P.mem C(recursor xs u)(boundAt xs u).
Theorem value_mem:forall c,c<length rows->P.mem C(value c)(type c).
Proof.
  intros c cb;unfold value,type;apply RecursiveHypothesis.holeFam_mem_piArgs.
  - intros xs prefixFit;unfold atPrefix,typeAt;apply RecursiveHypothesis.holeFam_mem_piArgs.
    + intros is fit;apply lamV_mem.
      * intros x memberValue;apply(rec_typed xs prefixFit).
        apply(UnionRecursion.tagged_mem C M H);[exact cb|exact(index_member xs c is(guarded xs prefixFit c cb)fit)|exact memberValue].
      * intros x memberValue;apply(@IsTy_of_mem_typeU V ST outLevel);apply(bound_typed xs prefixFit).
        apply(UnionRecursion.tagged_mem C M H);[exact cb|exact(index_member xs c is(guarded xs prefixFit c cb)fit)|exact memberValue].
    + intros;apply IsTy_piV.
  - intros;unfold typeAt;apply RecursiveHypothesis.piArgs_isTy;intros;apply IsTy_piV.
Qed.
End Value.
End GeneratedClassRecursorValue.
Print Assumptions GeneratedClassRecursorValue.full_app.
Print Assumptions GeneratedClassRecursorValue.value_mem.
