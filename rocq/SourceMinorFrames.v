(** Derive the actual minor's restoration, declared field domains and
    result-index reading from accepted constructor runs. Prefix parameter
    values are canonical openers, and the typed crest is obtained from
    its graded interpretation in the derived LFP frame. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Tuple Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck OpenTyping FlatPosMono
  HoleMono HoleFrame FlatTeleAcc FlatBlockAccess IndexedCtor CtorDataExtraction CtorReturn FieldInvariants
  FormerReplacementReading ClassOwnMetadata MinorDeclarationSupport BlockHoleFacts
  PrefixRestoration AcceptedMinorReadings NormalTelescopeDomains GeneratedMinorConclusion SourceClaims SourceFramedReading SourceMinorReadings.
Import ListNotations.
Unset Implicit Arguments.
Module SourceMinorFrames.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping FlatPositivityMono.
Section Reading.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (w:nat)(u:nat->nat)(ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum)
  (base:nat->V)(values:list V).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation dep:=(length values).
Local Abbreviation params:=(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base).
Local Abbreviation target:=(HoleMonotonicity.consList values base).
Local Abbreviation indices:=(MemberHoleFrames.indices C M H cval env phi u ids params).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval env phi k u ids params).
Local Abbreviation carrier:=(IndexedConstructors.carrier C M H cval env phi w k u indices frame
  (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data)).
Local Abbreviation source:=(frame carrier).
Variables(p:InductiveBlocks.BlockShape)(cvs:list ConstantVal)(find:Name->option ConstantInfo)(holes:list Expr).
Hypothesis context_run:blockNestCtx p cvs find=ret(ctx,holes).
Hypothesis enough_params:ctxNumParams ctx<=dep.
Hypothesis applications:FormerReplacementReading.FormerApplications cval env phi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(hiAt ctx 0)source.
Hypothesis normal:forall dep e nf,opWhnf ops env dep e=ret nf->SourceClaims.Red env model phi dep e nf.
Variables(m j:nat)(d:FlatBlockAccessibility.CtorDatum)(env0:Env)(cv former:ConstantVal)(nf:nat)
  (name:Name)(ni:nat)(sort:Level)(prop large:bool)(out:ConstantVal)(sorts:list Level)(recorded:list NestFieldKind*Expr).
Hypothesis datum:nth_error(data m)j=Some d.
Hypothesis levels:cv_lparams cv=ctxLps ctx.
Hypothesis member:InductiveBlocks.findNameIdx(ctxNames ctx)name=Some m.
Hypothesis ctor_run:checkSumCtor ops env0 env name(ctxLps ctx)(ctxNumParams ctx)ni sort prop large cv nf former=ret(out,sorts).
Hypothesis datum_match:ConstructorDataExtraction.DatumMatches ops env ctx holes(cv,nf)recorded d.
Hypothesis annotated:SourceFramedReading.On env model phi(MemberHoleFrames.accRel C M H cval env phi w k u ids params)(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Variables(classenv:Env)(tys:list Expr)(rd:ClassRead)(ms:list TargetMajor)(c:nat)(x:ClassCtor)
  (ctors:list(list(ConstantVal*nat)))(g:ClassGen).
Hypothesis class_run:classCtorOf ops classenv p tys rd ms c(cv,nf)=ret x.
Hypothesis own:Forall(ClassOwnMetadata.Own p ctors(ctxParams ctx))ms.
Hypothesis own_member:majorMember(nth c ms defaultMajor)=Some m.
Hypothesis gen_classes:genClasses g=ms.
Lemma arguments:majorArgs(nth c ms defaultMajor)=ctxParams ctx.
Proof. exact(MinorDeclarationSupport.own_arguments _ _ _ _ _ context_run ctors ms c m own own_member). Qed.
Lemma argument_count:majorNumParams(nth c ms defaultMajor)=ctxNumParams ctx.
Proof.
  assert(hc:c<length ms).
  { destruct(Nat.lt_ge_cases c(length ms));[assumption|rewrite nth_overflow in own_member by assumption;discriminate]. }
  rewrite Forall_forall in own;specialize(own _ (nth_In ms defaultMajor hc)m own_member).
  destruct own as[_[_[_[hn _]]]].
  rewrite hn;exact(eq_sym(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run))))).
Qed.
Theorem arguments_scoped:forall a,In a(majorArgs(nth c(genClasses g)defaultMajor))->Scoped dep a.
Proof.
  rewrite gen_classes,arguments;intros a ha;destruct(PrefixRestoration.parameters_scoped _ _ _ _ _ context_run a ha);split;lia.
Qed.
Lemma readings:
  Scoped dep(ctorDeclared x) /\ ctorNumFields x=length(FlatBlockAccessibility.datumNormals d) /\
  forall fvs res,openPisAtFvars(ctorNumFields x)(ctorDeclared x)dep=Some(fvs,res)->
  NormalTelescopeDomains.TypedReads cval env phi source target(FlatBlockAccessibility.normalFields ctx d)
    (FlatTelescopeAccessibility.readFields dep(map fvarTypeD fvs)) /\
  forall xs,length xs=ctorNumFields x->
  map(fun a=>interp cval env phi(HoleMonotonicity.consList xs target)(readAt(dep+ctorNumFields x)a))
    (skipn(ctxNumParams ctx)(getAppArgs res))=
  map(interp cval env phi(HoleMonotonicity.consList xs source))(FlatBlockAccessibility.resultIndices ctx d).
Proof.
  apply(SourceMinorReadings.readings C M H env model phi ops ctx normal p cvs find holes context_run
    env0 cv nf former name m ni sort prop large out sorts d recorded levels member ctor_run datum_match
    classenv p tys rd ms c x class_run own_member).
  - rewrite arguments;exact(proj1(proj2(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run))))).
  - exact applications.
  - exact(proj1(proj2 annotated source source ltac:(apply(MemberHoleFrames.accRel_refl C M H cval env phi w k u ids params);apply(Tuples.lfpTuple_mem C M H)))).
  - rewrite <-gen_classes;exact arguments_scoped.
  - unfold ST in *;rewrite arguments,(PrefixRestoration.parameters_read C M H cval env phi p cvs find ctx holes context_run base values enough_params),
      (PrefixRestoration.source_parameters C M H cval env phi p cvs find ctx holes context_run u ids base carrier values enough_params);reflexivity.
Qed.
Theorem declared_scope:Scoped dep(ctorDeclared x).
Proof. exact(proj1 readings). Qed.
Theorem field_count:ctorNumFields x=length(FlatBlockAccessibility.datumNormals d).
Proof. exact(proj1(proj2 readings)). Qed.
Theorem field_domains:forall fvs res,openPisAtFvars(ctorNumFields x)(ctorDeclared x)dep=Some(fvs,res)->
  NormalTelescopeDomains.TypedReads cval env phi source target(FlatBlockAccessibility.normalFields ctx d)
    (FlatTelescopeAccessibility.readFields dep(map fvarTypeD fvs)).
Proof. intros fvs res ho;exact(proj1(proj2(proj2 readings)fvs res ho)). Qed.
Theorem result_read:forall fvs res,openPisAtFvars(ctorNumFields x)(ctorDeclared x)dep=Some(fvs,res)->forall xs,
  HoleMonotonicity.SpineFit cval env phi source(FlatBlockAccessibility.normalFields ctx d)xs->
  GeneratedMinorConclusion.indices C M H cval env phi g c dep(ctorNumFields x)res(HoleMonotonicity.consList xs target)=
  GeneratedMinorConclusion.resultArgs C M H cval env phi ctx w u ids params data m j xs.
Proof.
  intros fvs res ho xs hx;pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ hx)as hlen.
  unfold FlatBlockAccessibility.normalFields in hlen;rewrite ConstructorFieldInvariants.readFields_length,<-field_count in hlen.
  unfold GeneratedMinorConclusion.indices;rewrite gen_classes,argument_count.
  unfold GeneratedMinorConclusion.resultArgs.
  assert(hr:nth_error(FlatBlockAccessibility.results ctx data m)j=Some(FlatBlockAccessibility.resultIndices ctx d))
    by(unfold FlatBlockAccessibility.results;rewrite nth_error_map,datum;reflexivity).
  rewrite(nth_error_nth _ _ []hr);exact(proj2(proj2(proj2 readings)fvs res ho)xs hlen).
Qed.
End Reading.
End SourceMinorFrames.
Print Assumptions SourceMinorFrames.field_domains.
Print Assumptions SourceMinorFrames.result_read.
