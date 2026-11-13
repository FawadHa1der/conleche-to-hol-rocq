(** The executed large-elimination field guards determine the raw payload
    from its raw result indices at a zero payload universe. This statement
    precedes normalization and is independent of the positivity language. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity OpenSyntaxFacts OpenTyping FlatPosMono HoleMono FlatTeleAcc
  FieldInvariants CtorCheckFacts FlatConstructorInstall SourceDeclaration SourceClaims SourceFrame
  ParameterComparison OpenTelescopeContext CheckedZeroDomains IndexedSingletonFields
  SpecializedTelescopeDomains ParameterResultReading AcceptedMinorReadings.
Import ListNotations.
Unset Implicit Arguments.
Module SourceRawSingletonFields.
Import BlockInstallation BlockPositivity OpenSyntaxFacts OpenTyping FlatPositivityMono.
Section Singleton.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(ops:CheckerOps).
Local Abbreviation cval:=(em_cval model).
Hypothesis infer:forall psi d e ty,opInfer ops env d e=ret ty->SourceClaims.Full env model psi d e ty.
Hypothesis sort:forall psi d e u,opEnsureSort ops env d e=ret u->SourceClaims.Red env model psi d e(ESort u).
Theorem unique:forall env0 name lps np ni s prop cv nf former out sorts,
  checkSumCtor ops env0 env name lps np ni s prop true cv nf former=ret(out,sorts)->
  forall pds body fields leaf,
  InductiveBlocks.stripPis np(cv_type cv)=Some(pds,body)->
  InductiveBlocks.stripPis nf body=Some(fields,leaf)->
  forall phi base ps,Level_eval phi s=0->HoleMonotonicity.SpineFit cval env phi base pds ps->
  forall xs ys,HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList ps base)fields xs->
  HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList ps base)fields ys->
  map(interp cval env phi(HoleMonotonicity.consList xs(HoleMonotonicity.consList ps base)))(skipn np(getAppArgs leaf))=
  map(interp cval env phi(HoleMonotonicity.consList ys(HoleMonotonicity.consList ps base)))(skipn np(getAppArgs leaf))->xs=ys.
Proof.
  intros env0 name lps np ni s prop cv nf former out sorts checked pds body fields leaf paramStrip fieldStrip phi base ps zero paramFit xs ys xFit yFit indices.
  destruct(ConstructorCheckFacts.checkSumCtor_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked)
    as[returned [typed [ds [result [pfvs [ptail [tfvs [ttail [fvs [rest [strip [head [arity [prefix [paramOpen [formerOpen [compare [fieldOpen [returnShape [resolved [indexResolved fieldChecks]]]]]]]]]]]]]]]]]]]]].
  destruct(SourceDeclaration.checked_scope _ _ _ typed)as[declared[closed bounded]].
  assert(free:fvarRange(cv_type cv)=0)by(exact(FlatConstructorInstallation.hasFvar_range _ closed)).
  assert(scoped:Scoped 0(cv_type cv))by(split;lia).
  assert(parameters:FlatTelescopeAccessibility.readFields 0(map fvarTypeD pfvs)=pds).
  { rewrite(SpecializedTelescopeDomains.opened_domains _ _ _ _ _ paramOpen scoped _ _ paramStrip).
    apply SpecializedTelescopeDomains.closeFields_no_free.
    exact(SpecializedTelescopeDomains.strip_scoped _ _ _ _ paramStrip 0 0 ltac:(lia)ltac:(lia)). }
  assert(paramCount:length ps=np).
  { pose proof(IndexedSingletonFields.fit_length C M H cval env phi _ _ _ paramFit)as count.
    rewrite(proj1(InductiveBlocks.stripPis_rebuild _ _ _ _ paramStrip))in count;exact count. }
  pose proof(ParameterComparison.closed_framed env model phi(cv_type cv)closed bounded
    (SourceDeclaration.closed_type_sound env model ops(fun psi=>infer psi 0)(fun psi=>sort psi 0)cv typed phi))as framed.
  destruct(OpenTelescopeContext.residual cval env phi _ _ _ _ _ paramOpen[]base framed I ps ltac:(rewrite parameters;exact paramFit))
    as[gamma[frame sat]].
  cbn[Nat.add]in frame.
  pose proof(CheckedZeroDomains.determines C M H env model phi ops(infer phi)(sort phi)
    nf ptail np fvs rest gamma _ (skipn np(getAppArgs rest))s sorts prop fieldOpen frame sat fieldChecks zero)as determines.
  destruct(openPisAtFvars_vars _ _ _ _ _ paramOpen)as[paramLen paramVars].
  assert(paramScopes:forall a,In a pfvs->Scoped np a).
  { intros a inside;apply In_nth_error in inside as[i selected].
    destruct(paramVars i a selected)as[ty equal];subst a.
    assert(i<length pfvs)by(apply nth_error_Some;rewrite selected;discriminate).
    unfold Scoped;cbn[fvarRange bvarBound Nat.add];split;lia. }
  pose proof(OpenTelescopeContext.values cval env phi _ _ _ _ _ paramOpen ps base paramCount)as paramValues.
  cbn[Nat.add]in paramValues.
  assert(rawFit:forall values,HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList ps base)
    (FlatTelescopeAccessibility.readFields np(map fvarTypeD fvs))values<->
    HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList ps base)fields values).
  { intro values;rewrite(SpecializedTelescopeDomains.closed_specialized_fit cval env phi pfvs(cv_type cv)ptail pds body nf fields leaf np fvs rest
      paramScopes free bounded ltac:(rewrite paramLen;exact paramStrip)fieldStrip
      (OpenTelescopeContext.substitution _ _ _ _ _ paramOpen)fieldOpen _ base values),paramValues;reflexivity. }
  destruct(AcceptedMinorReadings.strip_split _ _ _ _ _ strip)as[pds'[body'[fields'[paramsAgain fieldsAgain]]]].
  rewrite paramStrip in paramsAgain;inversion paramsAgain;subst pds' body'.
  rewrite fieldStrip in fieldsAgain;inversion fieldsAgain;subst fields' result.
  assert(indexReading:forall values,length values=nf->
    map(interp cval env phi(HoleMonotonicity.consList values(HoleMonotonicity.consList ps base)))
      (map(readAt(np+nf))(skipn np(getAppArgs rest)))=
    map(interp cval env phi(HoleMonotonicity.consList values(HoleMonotonicity.consList ps base)))(skipn np(getAppArgs leaf))).
  { intros values count;rewrite map_map.
    pose proof(ParameterResultReading.declared_indices cval env phi pfvs(cv_type cv)ptail nf ds leaf np fvs rest name(map LParam lps)
      paramScopes free bounded ltac:(rewrite paramLen;exact strip)head
      (OpenTelescopeContext.substitution _ _ _ _ _ paramOpen)fieldOpen values(HoleMonotonicity.consList ps base)base count)as equal.
    rewrite paramLen,paramValues in equal;exact equal. }
  apply(IndexedSingletonFields.unique C M H cval env phi _ _ _ determines xs ys
    (proj2(rawFit xs)xFit)(proj2(rawFit ys)yFit)).
  assert(xCount:length xs=nf).
  { pose proof(IndexedSingletonFields.fit_length C M H cval env phi _ _ _ xFit)as count.
    rewrite(proj1(InductiveBlocks.stripPis_rebuild _ _ _ _ fieldStrip))in count;exact count. }
  assert(yCount:length ys=nf).
  { pose proof(IndexedSingletonFields.fit_length C M H cval env phi _ _ _ yFit)as count.
    rewrite(proj1(InductiveBlocks.stripPis_rebuild _ _ _ _ fieldStrip))in count;exact count. }
  transitivity(map(interp cval env phi(HoleMonotonicity.consList xs(HoleMonotonicity.consList ps base)))(skipn np(getAppArgs leaf))).
  - exact(indexReading xs xCount).
  - transitivity(map(interp cval env phi(HoleMonotonicity.consList ys(HoleMonotonicity.consList ps base)))(skipn np(getAppArgs leaf))).
    + exact indices.
    + symmetry;exact(indexReading ys yCount).
Qed.
End Singleton.
End SourceRawSingletonFields.
Print Assumptions SourceRawSingletonFields.unique.
