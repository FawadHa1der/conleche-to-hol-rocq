(** Complete semantic runtime result for positive own-constructor rules:
    actual named computation, frozen RHS reading and reduct grading. The
    remaining source checker inference service is stated over the exact
    constructed temporary recursor-signature model. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor OpenTyping FlatPosMono HoleMono HoleFrame FlatTeleAcc FlatBlockAccess
  FormerCheckFacts BlockHoleFacts CtorReturn FieldInvariants CurriedFormerInstall CurriedConstructorInstall
  AssignedFormerApplications AcceptedPrefixParameters AcceptedMotiveRange FormerReplacementReading
  AcceptedSelectedMinor AcceptedPrefixApplications RecordedMinorSelection AcceptedRecursorStages
  BlockRecCheck FlatRecordedData ConstructorBatchFacts ConstructorGroupFacts CtorDataExtraction
  ClassOwnMetadata ClassMajorFacts ClassMotiveOrder ClassCtorFacts ClassFieldBounds
  BlockPrefixPositions BlockPrefixBindings GeneratedSlotList GeneratedSlotModel RecursiveMinor FlatRecursor TupleTower
  ResolvedBlockValues DeclaredValueLevels EnvironmentGrowth SourceClaims
  AcceptedMotiveModel FrozenBlockRecursor HoleAcc Access U4Slots AcceptedMinorModel SpineModel ConstructorDecoding IndexedCtor UnionRec RecursiveHypothesis
  AcceptedGraphRule InstalledRuleRHS InstalledRecursorEntry InstalledRuleSelection PositiveConstructorDecode
  GeneratedRecursorLevels GeneratedPrefixClosed ClassInputClosed FlatTableClosed AcceptedPrefixScope InductiveStageScopes
  SourceScopes GeneratedMinorResolution RecordedMinorResolution ClassCtorFacts BlockParameterValues BlockRecursorFacts
  GrowingReading RecursorBatchFacts AcceptedCtorReturn AcceptedInstalledRule AcceptedSpinalRule PositiveCarrierShape
  ConstructorApplicationShape FrozenConstructorApplications ConstructorGroupFacts FieldWalkFacts
  SignatureReading BareRecursorModel CheckedRuleTyping AcceptedRuleSpine.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedRuleContract.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping FlatPositivityMono.
Section Minor.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env0 env1 env2:Env)(model0:EnvModel env0)(model1:EnvModel env1)(model2:EnvModel env2)
  (phi:Name->nat)(ops:CheckerOps)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)
  (ctx:NestCtx)(holes:list Expr)(g:ClassGen)(pre:list Expr)(isorts:nat->Level)(ids:nat->list Expr)
  (dss:list(list FlatBlockAccessibility.CtorDatum))(base:nat->V).
Local Abbreviation data:=(fun m=>nth m dss []).
Local Abbreviation cval0:=(em_cval model0).
Local Abbreviation cval1:=(em_cval model1).
Local Abbreviation cval2:=(em_cval model2).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation w psi:=(Level_eval psi(ctxSort ctx)).
Local Abbreviation u psi:=(fun q=>Level_eval psi(isorts q)).
Local Abbreviation pds:=(AcceptedMotiveRange.parameters cvs ctx).
Hypothesis block_run:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis growth01:EnvironmentGrowth.Grows env0 cval0 env1 cval1.
Hypothesis growth12:EnvironmentGrowth.Grows env1 cval1 env2 cval2.
Hypothesis defeq:forall dep a b,opDefEq ops env0 dep a b=ret true->SourceClaims.DefEq env0 model0 phi dep a b.
Hypothesis types:forall cv,checkConstantVal ops env0 cv=ret tt->forall rho,
  WellDenoted cval0 env0 phi rho(cv_type cv) /\ IsTy(interp cval0 env0 phi rho(cv_type cv)).
Hypothesis gen_params:genParams g=ctxParams ctx.
Hypothesis gen_np:genNumParams g=ctxNumParams ctx.
Hypothesis prefix_run:prefixBinders g=Some pre.
Hypothesis resolved:forall m,m<k->ResolvedBlockValues.Support env0 ctx ids data(pds m).
Hypothesis declared:forall m,m<k->DeclaredValueLevels.Support(ctxLps ctx)ctx ids data(pds m).
Hypothesis sort_declared:Level_allParamsDefined(ctxLps ctx)(ctxSort ctx)=true.
Hypothesis indices_declared:forall q,q<k->Level_allParamsDefined(ctxLps ctx)(isorts q)=true.
Hypothesis metadata:forall m name,nth_error(ctxNames ctx)m=Some name->exists ci,
  Env_find env1 name=Some ci /\ cv_lparams(toConstantVal ci)=ctxLps ctx.
Hypothesis assignments:forall m name,nth_error(ctxNames ctx)m=Some name->forall psi,
  cval1 name psi=CurriedFormerInstallation.curried C M H cval0 env0 psi ctx(w psi)(u psi)ids data base(pds m)m.
Variables(ctors:list(list(ConstantVal*nat)))(outs:list(list(list NestFieldKind*Expr)))
  (sortss:nat->list(list Level))(rd:ClassRead)(initial ms:list TargetMajor)(prop large:bool)
  (slots:nat->nat->list RecursiveMinor.Slot).
Local Abbreviation table:=(FlatRecordedData.block ctx ctors dss).
Local Abbreviation ctorParams cv:=(FormerCheckFacts.parameters(ctxNumParams ctx)cv).
Hypothesis gen_classes:genClasses g=ms.
Hypothesis gen_slots:genSlots g=readSlots rd.
Hypothesis classes_run:checkBlockClasses ops env1 p(ctxParams ctx)ctors=ret(rd,initial).
Hypothesis normals_run:classesNfs ops env2 p(map cv_type cvs)table initial=ret ms.
Hypothesis classctors_run:classesCtors ops env2 p(map cv_type cvs)rd ms 0 ms=ret(genCtors g).
Hypothesis alignment:ConstructorDataExtraction.ListTriple
  (ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.DatumMatches ops env1 ctx holes))ctors outs dss.
Hypothesis unique:NoDup(map(fun ca=>cv_name(fst ca))(concat ctors)).
Hypothesis names_unique:NoDup(ctxNames ctx).
Hypothesis ctor_runs:forall m cs,nth_error ctors m=Some cs->
  checkSumCtors ops env1 env1(nth m(ctxNames ctx)NAnon)(ctxLps ctx)(ctxNumParams ctx)(length(ids m))(ctxSort ctx)prop large
    (nth m cvs InductiveBlocks.defaultCV)cs=ret(cs,sortss m).
Hypothesis levels:forall cv nf,In(cv,nf)(concat ctors)->cv_lparams cv=ctxLps ctx.
Hypothesis ctor_support:forall cv nf,In(cv,nf)(concat ctors)->ResolvedBlockValues.Support env1 ctx ids data(ctorParams cv).
Hypothesis ctor_declared:forall cv nf,In(cv,nf)(concat ctors)->DeclaredValueLevels.Support(ctxLps ctx)ctx ids data(ctorParams cv).
Hypothesis ctor_values:forall m cs,nth_error ctors m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
  Env_find env2(cv_name cv)=Some(CICtor cv(ctxNumParams ctx)nf) /\ forall psi,
  cval2(cv_name cv)psi=CurriedConstructorInstallation.curried C M H cval1 env1 psi ctx(w psi)(u psi)ids data base(ctorParams cv)m j.
Hypothesis defeq_current:forall dep a b,opDefEq ops env1 dep a b=ret true->SourceClaims.DefEq env1 model1 phi dep a b.
Hypothesis types_current:forall cv,checkConstantVal ops env1 cv=ret tt->forall rho,
  WellDenoted cval1 env1 phi rho(cv_type cv) /\ IsTy(interp cval1 env1 phi rho(cv_type cv)).
Hypothesis whnf:forall psi,WhnfTypeReading cval1 env1 psi ops.
Hypothesis scoped:forall m,m<k->forall d,In d(data m)->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Hypothesis graded:forall values,HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m,m<k->forall d,In d(data m)->GradedOn cval1 env1 phi
    (MemberHoleFrames.accRel C M H cval1 env1 phi(w phi)k(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base))
    (hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis index_props:forall values,HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m,m<k->u phi m=0->TupleTowers.PropS C M(TupleTowers.teleOfFields C M H cval1 env1 phi
    (HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)(ids m)).
Hypothesis source_slots:forall m j d,m<k->nth_error(data m)j=Some d->forall c cs cv nf recorded x,
  nth_error ctors m=Some cs->nth_error cs j=Some(cv,nf)->majorMember(nth c ms defaultMajor)=Some m->ConstructorDataExtraction.DatumMatches ops env1 ctx holes(cv,nf)recorded d->
  classCtorOf ops env2 p(map cv_type cvs)rd ms c(cv,nf)=ret x->
  Forall2(GeneratedSlotModel.Matches ctx ids d ms)(GeneratedSlotList.rows x)(slots m j).
Variables(formerTys:list Expr).
Hypothesis gen_types:genFormerTys g=formerTys.
Hypothesis former_types:resultMapM(classFormerTy env2 cvs)ms=ret formerTys.
Hypothesis index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Hypothesis sized:forall values,HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m,m<k->forall d,In d(data m)->FlatTelescopeAccessibility.FieldsBoundOn C M H cval1 env1 phi(w phi)
    (MemberHoleFrames.accRel C M H cval1 env1 phi(w phi)k(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base))
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(FlatBlockAccessibility.datumInputs d)).
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).

Variables(env3:Env)(model3:EnvModel env3)(block:list ConstantInfo)(gens:list ConstantVal)(envR:Env)
  (out:list(ConstantVal*(TargetMajor*list Expr))).
Local Abbreviation cval3:=(em_cval model3).
Local Abbreviation ks:=(GeneratedRecursorLevels.params p).
Local Abbreviation value psi m:=(FrozenBlockRecursor.value C M H cval1 cval2 env1 env2 psi ctx(w psi)(u psi)ids data base
  (FlatTelescopeAccessibility.readFields 0 pre)(Level_eval psi(genElim g))(BlockPrefixPositions.motivePos g)(BlockPrefixPositions.minorPos g ctors)slots m).
Local Abbreviation info i entry:=(CIRec(fst entry)(InductiveBlocks.majorIdxAt p i)(InductiveBlocks.rulePrefixAt p i)
  (tgtStoredRules(Env_find env2)(fst entry)(InductiveBlocks.rulePrefixAt p i)(fst(snd entry))(snd(snd entry)))).
Hypothesis installed:forall i entry,nth_error out i=Some entry->Env_find env3(cv_name(fst entry))=Some(info i entry) /\
  forall psi,cval3(cv_name(fst entry))psi=value psi(InductiveBlocks.recTgtAt p i).
Hypothesis pins:targetRecPins p block=ret tt.
Hypothesis types_run:classRecTysOk ops env2 g(InductiveBlocks.blockK p)(InductiveBlocks.bs_recs p)
  (map InductiveBlocks.rs_cvR(InductiveBlocks.bs_recs p))(readClasses rd)=ret gens.
Hypothesis rules_run:classRecsRulesOk ops env2 envR g(classRecOf(readClasses rd)gens)gens(readClasses rd)=ret out.
Hypothesis growth23:EnvironmentGrowth.Grows env2 cval2 env3 cval3.
Hypothesis env2_exact:env2=InductiveBlocks.consBlockCtors(InductiveBlocks.bs_nP p)ctors env1.
Hypothesis scopes0:SourceScopes.Scoped env0.
Hypothesis ctor_count:length ctors=k.
Hypothesis prefix_eq:genPrefix g=pre.
Hypothesis elim_eq:genElim g=structElimLevel(InductiveBlocks.bs_elim p)(InductiveBlocks.bs_large p).
Hypothesis envR_exact:envR=classFeR p(genClasses g)gens(readClasses rd)env2.
Hypothesis env3_exact:env3=consBlockRecsT(Env_find env2)p 0 out env2.
Lemma rhs_related:SignatureReading.Related envR env3.
Proof. rewrite envR_exact,env3_exact;exact(BareRecursorModel.checked _ _ _ _ _ _ _ _ _ rules_run). Qed.
Definition rhsModel:EnvModel envR:=SignatureReading.model env3 envR(SignatureReading.symmetric _ _ rhs_related)model3.
Hypothesis rhs_infer:forall e ty,opInfer ops envR 0 e=ret ty->SourceClaims.Full envR rhsModel phi 0 e ty.
Theorem positive_named:forall i rcv major rhss m j cv nf ps xs values is,
  nth_error out i=Some(rcv,(major,rhss))->majorMember major=Some m->m<k->
  nth_error(majorCtors major)j=Some(cv,nf)->w phi<>0->
  length values=length(FlatTelescopeAccessibility.readFields 0 pre)->length is=length(ids m)->
  length ps=ctxNumParams ctx->length xs=nf->
  SpineModel.Slots(interp cval3 env3 phi base(EConst(cv_name rcv)(map LParam ks)))
    (values++is++[SpineModel.apps(interp cval3 env3 phi base(EConst(cv_name cv)(map LParam(ctxLps ctx))))(ps++xs)])->
  SpineModel.apps(interp cval3 env3 phi base(EConst(cv_name rcv)(map LParam ks)))
    (values++is++[SpineModel.apps(interp cval3 env3 phi base(EConst(cv_name cv)(map LParam(ctxLps ctx))))(ps++xs)])<>pt->
  exists rule,nth_error(tgtStoredRules(Env_find env2)rcv(InductiveBlocks.rulePrefixAt p i)major rhss)j=Some rule /\
  rr_ctor rule=cv_name cv /\ rr_nfields rule=nf /\ rr_fire rule=FirePlain /\
  SpineModel.apps(interp cval3 env3 phi base(EConst(cv_name rcv)(map LParam ks)))
    (values++is++[SpineModel.apps(interp cval3 env3 phi base(EConst(cv_name cv)(map LParam(ctxLps ctx))))(ps++xs)])=
  SpineModel.apps(interp cval3 env3 phi base(rr_rhs rule))(values++xs) /\
  (forall rho,WellDenoted cval3 env3 phi rho(rr_rhs rule) /\
    interp cval3 env3 phi rho(rr_rhs rule)=interp cval3 env3 phi base(rr_rhs rule)) /\
  SpineModel.Slots(interp cval3 env3 phi base(rr_rhs rule))(values++xs).
Proof.
  intros i rcv major rhss m j cv nf ps xs values is hout hmember hm hctor hw hlen hilen hps hxs hslots hne.
  assert(hfit:HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values /\
    HoleMonotonicity.SpineFit cval1 env1 phi(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)(ids m)is /\
    SpineModel.apps(interp cval3 env3 phi base(EConst(cv_name cv)(map LParam(ctxLps ctx))))(ps++xs) ∈ˢ
      P.app C M(FrozenBlockRecursor.carrier C M H cval1 env1 phi ctx(w phi)(u phi)ids data base values m)(TupleTowers.tupW C M(u phi m)is)).
  { eapply AcceptedSpinalRule.fits with(env0:=env0)(model0:=model0)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)
      (ctx:=ctx)(holes:=holes)(g:=g)(pre:=pre)(isorts:=isorts)(ids:=ids)(dss:=dss)(base:=base)
      (ctors:=ctors)(outs:=outs)(sortss:=sortss)(rd:=rd)(initial:=initial)(ms:=ms)(prop:=prop)(large:=large)(slots:=slots)
      (formerTys:=formerTys)(envR:=envR)(block:=block)(gens:=gens)(out:=out);eassumption. }
  destruct hfit as[hv[his hmem]].
  assert(hchecked:forall q,q<k->forall d,In d(data q)->FlatBlockAccessibility.DatumChecked ops env1 ctx d).
  { intros q hq d hd;exact(ConstructorBatchFacts.data_checked _ _ _ _ _ _ _ alignment q d hd). }
  assert(hi:TupleTowers.tupW C M(u phi m)is ∈ˢ MemberHoleFrames.indices C M H cval1 env1 phi(u phi)ids
    (HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)m)
    by(exact(MemberHoleFrames.indices_fit C M H cval1 env1 phi(u phi)ids _ m is his)).
  pose proof(PositiveCarrierShape.proper C M H cval1 env1 phi ops ctx(w phi)(u phi)ids
    (HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)data(whnf phi)hchecked scoped(graded values hv)(sized values hv)arity
    OccChoice TupleExt TreeMeta m _ _ hw hm hi hmem)as[hnotempty hnotpt].
  destruct(RecursorBatchFacts.rules_indexed _ _ _ _ _ _ _ _ rules_run i rcv major rhss hout)as[c[hcvGen[hclassPos[hmajor hrules]]]].
  assert(hown:Forall(ClassOwnMetadata.Own p ctors(ctxParams ctx))ms).
  { apply(ClassOwnMetadata.classesNfs_own ops env2 p(map cv_type cvs)table initial ms ctors(ctxParams ctx));
      [exact(ClassOwnMetadata.checked_own _ _ _ _ _ _ _ classes_run)|exact normals_run]. }
  assert(hmember':majorMember(nth c ms defaultMajor)=Some m)by(rewrite <-gen_classes,<-hmajor;exact hmember).
  assert(hcb:c<length ms).
  { destruct(Nat.lt_ge_cases c(length ms));[assumption|rewrite nth_overflow in hmember' by assumption;discriminate]. }
  pose proof(proj1(Forall_forall _ _)hown _ (nth_In ms defaultMajor hcb)m hmember')as[_[_[_[_[_[hcsrc _]]]]]].
  assert(hcs:nth_error ctors m=Some(nth m ctors[]))by(apply nth_error_nth';rewrite ctor_count;exact hm).
  assert(hcv:nth_error(nth m ctors[])j=Some(cv,nf))by(rewrite <-hcsrc,<-gen_classes,<-hmajor;exact hctor).
  destruct(ConstructorDataExtraction.triple_nth _ _ _ _ _ _ _ alignment m _ hcs)as[os[ds[hos[hds htriple]]]].
  destruct(ConstructorDataExtraction.triple_nth _ _ _ _ _ _ _ htriple j(cv,nf)hcv)as[recorded[d[hrecorded[hd hdatum]]]].
  assert(hdatumpos:nth_error(data m)j=Some d)by(rewrite(nth_error_nth _ _ []hds);exact hd).
  assert(hall:In(cv,nf)(concat ctors))by(apply in_concat;exists(nth m ctors[]);split;[exact(nth_error_In _ _ hcs)|exact(nth_error_In _ _ hcv)]).
  destruct(proj2(ConstructorGroupFacts.checkSumCtors_items _ _ _ _ _ _ _ _ _ _ _ _ _ _(ctor_runs m _ hcs))j cv nf hcv)as[sorts[hsorts hctorcheck]].
  pose proof(ConstructorGroupFacts.checkSumCtor_parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hctorcheck)as hparameters.
  pose proof(proj1(InductiveBlocks.stripPis_rebuild _ _ _ _ hparameters))as hnp.
  assert(hfs:nth_error(FlatBlockAccessibility.fields ctx data m)j=Some(FlatBlockAccessibility.normalFields ctx d))
    by(unfold FlatBlockAccessibility.fields;rewrite nth_error_map,hdatumpos;reflexivity).
  assert(hnf:length(nth j(FlatBlockAccessibility.fields ctx data m)[])=nf).
  { rewrite(nth_error_nth _ _ []hfs);unfold FlatBlockAccessibility.normalFields;rewrite FieldInvariants.ConstructorFieldInvariants.readFields_length.
    destruct hdatum as[[hfields _][hnum _]];rewrite(proj2(proj2(ConstructorFieldWalk.fieldsD_lengths _ _ _ _ _ _ _ _ _ _ _ hfields)));exact hnum. }
  destruct(ctor_values m _ hcs j cv nf hcv)as[hlookup hvalue].
  destruct(EnvironmentGrowth.grows_find_value growth23 _ hlookup)as[hlookup3 hvalue3].
  assert(hj:j<length(data m))by(apply nth_error_Some;rewrite hdatumpos;discriminate).
  pose proof(FrozenConstructorApplications.constant_read C M H cval1 cval3 env1 env3 ctx isorts ids data base(ctorParams cv)m j(cv_name cv)
    (CICtor cv(ctxNumParams ctx)nf)hm hj(em_cval_congr model1)(ctor_declared cv nf hall)sort_declared indices_declared
    hlookup3(levels cv nf hall)(fun psi=>eq_trans(hvalue3 psi)(hvalue psi))phi base)as hread.
  pose proof(ConstructorApplicationShape.full C M H cval1 env1 phi ctx(w phi)(u phi)ids data base(ctorParams cv)m j ps xs
    ltac:(rewrite hnp;exact hps)ltac:(rewrite hnf;exact hxs))as hshape.
  assert(hinj:SpineModel.apps(interp cval3 env3 phi base(EConst(cv_name cv)(map LParam(ctxLps ctx))))(ps++xs)=IndexedConstructors.injection C M(w phi)j xs).
  { unfold ST in hread|-*;rewrite hread;destruct hshape as[he|[he|he]];[exact he|exfalso;apply hnotempty|exfalso;apply hnotpt];
      unfold ST;rewrite hread;exact he. }
  rewrite hinj in hmem|-*.
  assert(hcompute:exists rule,nth_error(tgtStoredRules(Env_find env2)rcv(InductiveBlocks.rulePrefixAt p i)major rhss)j=Some rule /\
    rr_ctor rule=cv_name cv /\ rr_nfields rule=nf /\ rr_fire rule=FirePlain /\
    SpineModel.apps(interp cval3 env3 phi base(EConst(cv_name rcv)(map LParam ks)))
      (values++is++[IndexedConstructors.injection C M(w phi)j xs])=
    SpineModel.apps(interp cval3 env3 phi base(rr_rhs rule))(values++xs)).
  { eapply AcceptedInstalledRule.positive_rule with(env0:=env0)(model0:=model0)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)
    (ctx:=ctx)(holes:=holes)(g:=g)(pre:=pre)(isorts:=isorts)(ids:=ids)(dss:=dss)(base:=base)
    (ctors:=ctors)(outs:=outs)(sortss:=sortss)(rd:=rd)(initial:=initial)(ms:=ms)(prop:=prop)(large:=large)(slots:=slots)
    (formerTys:=formerTys)(envR:=envR)(block:=block)(gens:=gens)(out:=out);eassumption. }
  assert(hgrading:exists rule,nth_error(tgtStoredRules(Env_find env2)rcv(InductiveBlocks.rulePrefixAt p i)major rhss)j=Some rule /\
    rr_ctor rule=cv_name cv /\ rr_nfields rule=nf /\ rr_fire rule=FirePlain /\
    (forall rho,WellDenoted cval3 env3 phi rho(rr_rhs rule) /\
      interp cval3 env3 phi rho(rr_rhs rule)=interp cval3 env3 phi base(rr_rhs rule)) /\
    SpineModel.Slots(interp cval3 env3 phi base(rr_rhs rule))(values++xs)).
  { eapply AcceptedRuleSpine.positive_slots with(env0:=env0)(model0:=model0)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)
    (ctx:=ctx)(holes:=holes)(g:=g)(pre:=pre)(isorts:=isorts)(ids:=ids)(dss:=dss)(base:=base)
    (ctors:=ctors)(outs:=outs)(sortss:=sortss)(rd:=rd)(initial:=initial)(ms:=ms)(prop:=prop)(large:=large)(slots:=slots)
    (formerTys:=formerTys)(envR:=envR)(block:=block)(gens:=gens)(out:=out);eassumption. }
  destruct hcompute as[r[hr[hn[hf[hfire heq]]]]];destruct hgrading as[r'[hr'[hn'[hf'[hfire'[hrhsread hslots']]]]]].
  rewrite hr in hr';inversion hr';subst r';exists r;split;[exact hr|split;[exact hn|split;[exact hf|split;[exact hfire|]]]].
  split;[exact heq|split;assumption].
  Unshelve. all: assumption.
Qed.
End Minor.
End AcceptedRuleContract.
Print Assumptions AcceptedRuleContract.positive_named.
