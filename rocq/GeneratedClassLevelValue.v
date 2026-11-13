(** The actual generated class graph and its curried values respect
    pointwise universe assignments, with explicit motive and minor congruence. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockParts BlockInstall BlockPositivity BlockRecursor OpenTyping HoleMono HoleFrame FlatTeleAcc
  StoredLfpDatum StoredClassFamily SourceTargetClasses SourceCanonicalClasses SourceClassPoint
  GeneratedCallData GeneratedCallLevelReading GeneratedClassGraphTransfer StoredLevelSyntax SourceClassLevelReading GeneratedClassRecursorValue NestedClassInd NestedNodeCalls UnionRec GraphRec RecursiveHypothesis TupleTower.
Import ListNotations.
Unset Implicit Arguments.
Module GeneratedClassLevelValue.
Import BlockInstallation BlockPositivity BlockRecursors.
Section Value.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(own:StoredLfpDatum.Data V)(blocks:list(StoredLfpDatum.Data V))
  (cval:Name->(Name->nat)->V)(env:Env)(p:InductiveBlocks.BlockShape)(rows:list SourceTargetClasses.Row)
  (g:ClassGen)(rd:ClassRead)(prefix:list Expr)(phi psi:Name->nat)(base:nat->V).
Local Abbreviation datum:=(SourceCanonicalClasses.datum own blocks env rows).
Local Abbreviation levels:=(SourceCanonicalClasses.levels env rows phi).
Local Abbreviation member:=(SourceCanonicalClasses.member own blocks env p rows).
Local Abbreviation frame:=(SourceCanonicalClasses.frame C M H cval env p rows phi base).
Local Abbreviation indices:=(SourceCanonicalClasses.indices C M H own blocks cval env p rows phi base).
Local Abbreviation carrier:=(SourceCanonicalClasses.carrier C M H own blocks cval env p rows phi base).
Local Abbreviation injection:=(SourceCanonicalClasses.injection own blocks env p rows phi).
Local Abbreviation fitted:=(SourceCanonicalClasses.fitted C M H own blocks cval env p rows phi base).
Local Abbreviation point:=(SourceClassPoint.point C M own blocks env p rows phi).
Hypothesis values:forall n a b,(forall k,a k=b k)->cval n a=cval n b.
Hypothesis equal:forall n,phi n=psi n.
Hypothesis ownSyntax:StoredLevelSyntax.Holds own.
Hypothesis syntax:forall c,StoredLevelSyntax.Holds(datum c).
Hypothesis clauses:forall c,c<length rows->StoredLfpDatum.Clause C M H(datum c)cval.
Hypothesis bounded:forall c,c<length rows->member c<StoredLfpDatum.width(datum c).
Hypothesis parameters:forall xs,HoleMonotonicity.SpineFit cval env phi base(FlatTelescopeAccessibility.readFields 0 prefix)xs->
  forall c,c<length rows->StoredLfpDatum.ParameterSat C M H(datum c)(levels c)(frame xs c).
Hypothesis parameters':forall xs,HoleMonotonicity.SpineFit cval env phi base(FlatTelescopeAccessibility.readFields 0 prefix)xs->
  forall c,c<length rows->StoredLfpDatum.ParameterSat C M H(datum c)(SourceCanonicalClasses.levels env rows psi c)
    (SourceCanonicalClasses.frame C M H cval env p rows psi base xs c).
Variables(outLevel:nat)(boundAt boundAt':list V->V->V)(stepAt stepAt':list V->nat*(nat*list V)->V->V).
Hypothesis bounds:forall xs,HoleMonotonicity.SpineFit cval env phi base(FlatTelescopeAccessibility.readFields 0 prefix)xs->
  forall u,P.mem C u(GeneratedClassRecursorValue.universe C M H own blocks cval env p rows phi base xs)->
    boundAt xs u=boundAt' xs u.
Hypothesis steps:forall xs,HoleMonotonicity.SpineFit cval env phi base(FlatTelescopeAccessibility.readFields 0 prefix)xs->
  forall u,P.mem C u(GeneratedClassRecursorValue.universe C M H own blocks cval env p rows phi base xs)->
  forall e,GeneratedClassRecursorValue.decoding C M H own blocks cval env p rows phi base xs u e->
    forall graph,stepAt xs e graph=stepAt' xs e graph.
Lemma point_equal:forall c is,point c is=SourceClassPoint.point C M own blocks env p rows psi c is.
Proof. intros;apply SourceClassLevelReading.point;[exact equal|apply syntax]. Qed.
Lemma indices_equal:forall xs c,indices xs c=SourceCanonicalClasses.indices C M H own blocks cval env p rows psi base xs c.
Proof.
  intros;apply SourceClassLevelReading.indices;[exact values|exact equal|exact ownSyntax|apply syntax].
Qed.
Lemma carrier_equal:forall xs,HoleMonotonicity.SpineFit cval env phi base(FlatTelescopeAccessibility.readFields 0 prefix)xs->
  forall c,c<length rows->carrier xs c=SourceCanonicalClasses.carrier C M H own blocks cval env p rows psi base xs c.
Proof.
  intros xs fit c cb;apply SourceClassLevelReading.carrier;
    [exact values|exact equal|apply syntax|exact(clauses c cb)|exact(bounded c cb)|exact(parameters xs fit c cb)|exact(parameters' xs fit c cb)].
Qed.
Theorem recursor:forall xs,HoleMonotonicity.SpineFit cval env phi base(FlatTelescopeAccessibility.readFields 0 prefix)xs->forall u,
  GeneratedClassRecursorValue.recursor C M H own blocks cval env p rows g rd phi base outLevel boundAt stepAt xs u=
  GeneratedClassRecursorValue.recursor C M H own blocks cval env p rows g rd psi base outLevel boundAt' stepAt' xs u.
Proof.
  intros xs fit u;unfold GeneratedClassRecursorValue.recursor,GeneratedClassRecursorValue.universe,
    GeneratedClassRecursorValue.decoding,GeneratedClassRecursorValue.predecessors.
  apply(GeneratedClassGraphTransfer.recursor C M H).
  - intros;apply indices_equal.
  - intros c cb;exact(carrier_equal xs fit c cb).
  - intros c cb j fs;apply SourceClassLevelReading.injection with (C:=C)(M:=M)(H:=H)(cval:=cval);[exact equal|apply syntax|exact(clauses c cb)].
  - intros c cb t j fs;apply SourceClassLevelReading.fitted;
      [exact values|exact equal|apply syntax|exact(clauses c cb)|exact(parameters xs fit c cb)|exact(parameters' xs fit c cb)].
  - intros;apply GeneratedCallLevelReading.calls;[exact values|exact equal|apply point_equal].
  - exact(bounds xs fit).
  - exact(steps xs fit).
Qed.
Theorem atPrefix:forall xs,HoleMonotonicity.SpineFit cval env phi base(FlatTelescopeAccessibility.readFields 0 prefix)xs->
  forall c,c<length rows->
  GeneratedClassRecursorValue.atPrefix C M H own blocks cval env p rows g rd phi base outLevel boundAt stepAt xs c=
  GeneratedClassRecursorValue.atPrefix C M H own blocks cval env p rows g rd psi base outLevel boundAt' stepAt' xs c.
Proof.
  intros xs fit c cb;unfold GeneratedClassRecursorValue.atPrefix.
  rewrite(SourceClassLevelReading.frame C M H cval env p rows base values phi psi equal xs c).
  rewrite(StoredLevelSyntax.index_fields(datum c)_ _(syntax c _ _
    (SourceClassLevelReading.levels env rows phi psi equal c))(member c)).
  apply GeneratedCallLevelReading.hole.
  - intros n a b same;exact(StoredLevelSyntax.frozen_values(datum c)a b(syntax c a b same)n).
  - exact(SourceClassLevelReading.levels env rows phi psi equal c).
  - intros is indexFit.
    unfold GeneratedClassRecursorValue.point.
    rewrite(carrier_equal xs fit c cb),(point_equal c is).
    apply lamV_congr;intros x major;apply recursor;exact fit.
Qed.
Theorem value:forall c,c<length rows->
  GeneratedClassRecursorValue.value C M H own blocks cval env p rows g rd prefix phi base outLevel boundAt stepAt c=
  GeneratedClassRecursorValue.value C M H own blocks cval env p rows g rd prefix psi base outLevel boundAt' stepAt' c.
Proof.
  intros c cb;unfold GeneratedClassRecursorValue.value;apply GeneratedCallLevelReading.hole;
    [exact values|exact equal|intros xs fit;exact(atPrefix xs fit c cb)].
Qed.
End Value.
End GeneratedClassLevelValue.
Print Assumptions GeneratedClassLevelValue.recursor.
Print Assumptions GeneratedClassLevelValue.value.
