(** Accepted constructor metadata and named assignments imply membership
    of the actual selected prefix minor in the frozen graph's minor type.
    Restoration, original/normal field agreement, result indices, motive
    bindings and constructor application are derived by the checked bridges.
    Parameter fit is derived from the actual former/constructor comparison
    stages; source grading and finite declaration support stay explicit. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Tuple Syntax Denotes Semantics SpineModel
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck OpenTyping FlatPosMono
  HoleMono HoleFrame FlatTeleAcc FlatBlockAccess FlatFieldTelescope IndexedCtor RecursiveMinor FlatRecursor TupleTower
  CtorDataExtraction CtorReturn FieldInvariants FormerCheckFacts FormerReplacementReading AcceptedCtorReturn
  ClassOwnMetadata ClassMajorFacts ClassCtorFacts ClassMotiveOrder GeneratedSlotList GeneratedSlotModel
  GeneratedMinorScopes GeneratedMinorConclusion GeneratedMajorReading GeneratedMinorReading MinorSlotFacts
  ResolvedReading ResolvedBlockValues DeclaredValueLevels CurriedConstructorInstall
  BlockHoleFacts BlockFormerLookups FlatRecordedData GeneratedMinorResolution RecordedMinorResolution MinorDeclarationSupport
  GrowingMinorModel NormalTelescopeDomains FreeReplacementReading RestoredTelescopeSyntax RestoredTelescopeReading
  AcceptedMinorFrames PrefixRestoration BlockPrefixPositions BlockPrefixBindings
  FrozenConstructorApplications FrozenBlockParameters InstalledMinorConstructor PrefixParameterValues
  EnvironmentGrowth GrowingReading SourceClaims.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedSelectedMinor.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping FlatPositivityMono.
Lemma forall2_left:forall A B(R:A->B->Prop)xs ys,Forall2 R xs ys->forall a,In a xs->exists b,R a b.
Proof.
  intros A B R xs ys ht;induction ht;intros a ha;[contradiction|].
  destruct ha as[<-|ha];[exists y;exact H|exact(IHht a ha)].
Qed.
Section Membership.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env env':Env)(model:EnvModel env)(cval':Name->(Name->nat)->V)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)
  (isorts:nat->Level)(ids:nat->list Expr)(data:nat->list FlatBlockAccessibility.CtorDatum)
  (base:nat->V)(allvalues:list V)(g:ClassGen)(rd:ClassRead)(ms:list TargetMajor)(c pos:nat)(x:ClassCtor)(ihmeta:list(nat*nat)).
Local Abbreviation cval:=(em_cval model).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation w:=(Level_eval phi(ctxSort ctx)).
Local Abbreviation u:=(fun q=>Level_eval phi(isorts q)).
Local Abbreviation dep:=(genNumParams g+pos).
Local Abbreviation values:=(firstn dep allvalues).
Local Abbreviation ps:=(firstn(ctxNumParams ctx)values).
Local Abbreviation params:=(HoleMonotonicity.consList ps base).
Local Abbreviation target:=(HoleMonotonicity.consList values base).
Local Abbreviation indices:=(MemberHoleFrames.indices C M H cval env phi u ids params).
Local Abbreviation frame:=(MemberHoleFrames.frame C M H cval env phi k u ids params).
Local Abbreviation carrier:=(IndexedConstructors.carrier C M H cval env phi w k u indices frame
  (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data)).
Local Abbreviation motives:=(BlockPrefixBindings.motives(P.pt C M)g allvalues).
Variables(p:InductiveBlocks.BlockShape)(cvs:list ConstantVal)(holes:list Expr)
  (ctors:list(list(ConstantVal*nat)))(tys:list Expr)(table:list NestCtorNf)
  (slots:nat->nat->list RecursiveMinor.Slot)(m j:nat)(d:FlatBlockAccessibility.CtorDatum)
  (cv former:ConstantVal)(nf:nat)(env0:Env)(name:Name)(sort:Level)(prop large:bool)(out:ConstantVal)(sorts:list Level)
  (recorded:list NestFieldKind*Expr)(pre:list Expr).
Local Abbreviation pds:=(FormerCheckFacts.parameters(ctxNumParams ctx)cv).
Hypothesis context_run:blockNestCtx p cvs(Env_find env)=ret(ctx,holes).
Hypothesis gen_classes:genClasses g=ms.
Hypothesis gen_params:genParams g=ctxParams ctx.
Hypothesis gen_np:genNumParams g=ctxNumParams ctx.
Hypothesis gen_slots:genSlots g=readSlots rd.
Hypothesis prefix_run:prefixBinders g=Some pre.
Hypothesis prefix_fit:HoleMonotonicity.SpineFit cval' env' phi base(FlatTelescopeAccessibility.readFields 0 pre)allvalues.
Hypothesis slot_order:ClassMotiveOrder.Ordered 0(readSlots rd).
Hypothesis coverage:ClassMajorFacts.Coverage k ms.
Hypothesis own:Forall(ClassOwnMetadata.Own p ctors(ctxParams ctx))ms.
Hypothesis own_member:majorMember(nth c ms defaultMajor)=Some m.
Hypothesis class_run:classCtorOf ops env' p tys rd ms c(cv,nf)=ret x.
Hypothesis minor_slot:classMinorSlot rd c(cv_name(ctorVal x))=ret(pos,ihmeta).
Hypothesis ctor_unique:NoDup(map(fun y=>cv_name(ctorVal y))(nth c(genCtors g)[])).
Hypothesis ctor_in:In x(nth c(genCtors g)[]).
Hypothesis table_subset:forall e,In e(majorNfs(nth c ms defaultMajor))->In e table.
Hypothesis table_unique:NoDup(map nfCtor table).
Hypothesis table_entry:In(FlatRecordedData.record ctx(cv,nf)d)table.
Hypothesis matches:Forall2(GeneratedSlotModel.Matches ctx ids d ms)(GeneratedSlotList.rows x)(slots m j).
Hypothesis member:InductiveBlocks.findNameIdx(ctxNames ctx)name=Some m.
Hypothesis datum:nth_error(data m)j=Some d.
Hypothesis ctor_run:checkSumCtor ops env0 env name(ctxLps ctx)(ctxNumParams ctx)(length(ids m))sort prop large cv nf former=ret(out,sorts).
Hypothesis datum_match:ConstructorDataExtraction.DatumMatches ops env ctx holes(cv,nf)recorded d.
Hypothesis levels:cv_lparams cv=ctxLps ctx.
Hypothesis growth:EnvironmentGrowth.Grows env cval env' cval'.
Hypothesis resolved:ResolvedBlockValues.Support env ctx ids data pds.
Hypothesis declared:DeclaredValueLevels.Support(ctxLps ctx)ctx ids data pds.
Hypothesis sort_declared:Level_allParamsDefined(ctxLps ctx)(ctxSort ctx)=true.
Hypothesis indices_declared:forall q,q<k->Level_allParamsDefined(ctxLps ctx)(isorts q)=true.
Hypothesis found:Env_find env'(cv_name cv)=Some(CICtor cv(ctxNumParams ctx)nf).
Hypothesis assigned:forall psi,cval'(cv_name cv)psi=CurriedConstructorInstallation.curried C M H cval env psi ctx
  (Level_eval psi(ctxSort ctx))(fun q=>Level_eval psi(isorts q))ids data base pds m j.
Variables(initialenv:Env)(initialmodel:EnvModel initialenv)(rawp:InductiveBlocks.BlockShape)(isRec:bool).
Hypothesis former_run:checkBlockInds ops initialenv rawp isRec=ret(env,(cvs,p)).
Hypothesis former_member:nth_error cvs m=Some former.
Hypothesis former_growth:EnvironmentGrowth.Grows initialenv(em_cval initialmodel)env cval.
Hypothesis defeq_initial:forall dep a b,opDefEq ops initialenv dep a b=ret true->SourceClaims.DefEq initialenv initialmodel phi dep a b.
Hypothesis types_initial:forall v,checkConstantVal ops initialenv v=ret tt->forall rho,
  WellDenoted(em_cval initialmodel)initialenv phi rho(cv_type v) /\ IsTy(interp(em_cval initialmodel)initialenv phi rho(cv_type v)).
Hypothesis defeq_current:forall dep a b,opDefEq ops env dep a b=ret true->SourceClaims.DefEq env model phi dep a b.
Hypothesis types_current:forall v,checkConstantVal ops env v=ret tt->forall rho,
  WellDenoted cval env phi rho(cv_type v) /\ IsTy(interp cval env phi rho(cv_type v)).
Hypothesis whnf:WhnfTypeReading cval env phi ops.
Hypothesis checked:forall q,q<k->forall z,In z(data q)->FlatBlockAccessibility.DatumChecked ops env ctx z.
Hypothesis scoped:forall q,q<k->forall z,In z(data q)->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest z).
Hypothesis graded:forall q,q<k->forall z,In z(data q)->GradedOn cval env phi
  (MemberHoleFrames.accRel C M H cval env phi w k u ids params)(hiAt ctx 0)(FlatBlockAccessibility.datumCrest z).
Hypothesis former_arity:forall q name,nth_error(ctxNames ctx)q=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids q).
Hypothesis former_apps:FormerReplacementReading.FormerApplications cval env phi(ctxNames ctx)(map LParam(ctxLps ctx))(ctxParams ctx)holes(hiAt ctx 0)(frame carrier).
Hypothesis index_props:forall q,q<k->u q=0->TupleTowers.PropS C M(TupleTowers.teleOfFields C M H cval env phi params(ids q)).
Lemma congr:forall name psi psi',(forall n,psi n=psi' n)->cval name psi=cval name psi'.
Proof. exact(em_cval_congr model). Qed.
Lemma lookup:ResolvedReading.LookupExt env env'.
Proof. exact(GrowingReading.lookup _ _ _ _ growth). Qed.
Lemma value_growth:ResolvedReading.ValuesExt cval cval' env.
Proof. exact(GrowingReading.values _ _ _ _ growth). Qed.
Lemma member_bound:m<k.
Proof. apply InductiveBlocks.findNameIdx_sound in member;apply nth_error_Some;rewrite member;discriminate. Qed.
Lemma datum_in:In d(data m).
Proof. eapply nth_error_In;exact datum. Qed.
Lemma parameter_count:length(genParams g)=genNumParams g.
Proof. rewrite gen_params,gen_np;exact(proj1(proj2(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run))))). Qed.
Lemma depth_bound:dep<length allvalues.
Proof.
  destruct(MinorSlotFacts.checked_prefix_minor g pre rd pos c x ihmeta gen_slots prefix_run parameter_count minor_slot ctor_unique ctor_in)as[ty[ht hm]].
  pose proof(ConstructorReturnReading.spineFit_length V ST cval' env' phi _ _ _ prefix_fit)as hl.
  rewrite ConstructorFieldInvariants.readFields_length in hl;rewrite hl;apply nth_error_Some;rewrite ht;discriminate.
Qed.
Lemma values_length:length values=dep.
Proof. rewrite length_firstn,Nat.min_l;[reflexivity|pose proof depth_bound;lia]. Qed.
Lemma enough_params:ctxNumParams ctx<=length values.
Proof. rewrite values_length,<-gen_np;lia. Qed.
Lemma weak_matches:Forall2(GeneratedSlotList.Matches ctx ids d)(GeneratedSlotList.rows x)(slots m j).
Proof.
  clear -matches;induction matches as[|row s rows ss hm ht ih];[constructor|].
  constructor;[exact(proj1 hm)|exact(ih ht)].
Qed.
Lemma strong_match:forall row s,GeneratedSlotList.Matches ctx ids d row s->In row(GeneratedSlotList.rows x)->
  majorMember(nth(fst(snd row))ms defaultMajor)=Some(RecursiveMinor.slotTarget s).
Proof.
  intros row s hm hr.
  (* The target is identified by its retained field, even when a row is
     encountered through the weak relation used by the reading theorem. *)
  assert(hex:exists s',GeneratedSlotModel.Matches ctx ids d ms row s').
  { exact(forall2_left _ _ _ _ _ matches row hr). }
  destruct hex as[s'[[hi'[hok' rest']]htarget]].
  destruct hm as[hi[hok rest]].
  destruct hok as[hk[ht _]],hok' as[hk'[ht' _]].
  rewrite hi in hk;rewrite hi' in hk';rewrite hk in hk';inversion hk' as[hkind].
  unfold FlatFieldTelescope.Targets in ht,ht';rewrite <-hkind in ht'.
  assert(he:RecursiveMinor.slotTarget s'=RecursiveMinor.slotTarget s)by(destruct ht,ht';congruence).
  rewrite <-he;exact htarget.
Qed.
Lemma field_readings:
  Scoped dep(ctorDeclared x) /\ ctorNumFields x=length(FlatBlockAccessibility.datumNormals d) /\
  forall fvs res,openPisAtFvars(ctorNumFields x)(ctorDeclared x)dep=Some(fvs,res)->
  NormalTelescopeDomains.TypedReads cval env phi(frame carrier)target(FlatBlockAccessibility.normalFields ctx d)
    (FlatTelescopeAccessibility.readFields dep(map fvarTypeD fvs)) /\
  forall xs,length xs=ctorNumFields x->
  map(fun a=>interp cval env phi(HoleMonotonicity.consList xs target)(readAt(dep+ctorNumFields x)a))
    (skipn(ctxNumParams ctx)(getAppArgs res))=
  map(interp cval env phi(HoleMonotonicity.consList xs(frame carrier)))(FlatBlockAccessibility.resultIndices ctx d).
Proof.
  pose proof(AcceptedMinorFrames.readings C M H cval env phi ops ctx w u ids data base values p cvs(Env_find env)holes
    context_run enough_params former_apps whnf m d env0 cv former nf name(length(ids m))sort prop large out sorts recorded
    levels member ctor_run datum_match(scoped m member_bound d datum_in)(graded m member_bound d datum_in)
    env' tys rd ms c x ctors g class_run own own_member gen_classes)as hr.
  rewrite values_length in hr;exact hr.
Qed.
Lemma arguments:majorArgs(nth c ms defaultMajor)=ctxParams ctx.
Proof. exact(MinorDeclarationSupport.own_arguments _ _ _ _ _ context_run ctors ms c m own own_member). Qed.
Lemma class_parameters:majorNumParams(nth c ms defaultMajor)=ctxNumParams ctx /\
  majorLevels(nth c ms defaultMajor)=map LParam(ctxLps ctx).
Proof.
  assert(hc:c<length ms).
  { destruct(Nat.lt_ge_cases c(length ms));[assumption|rewrite nth_overflow in own_member by assumption;discriminate]. }
  pose proof own as ho;rewrite Forall_forall in ho;specialize(ho _ (nth_In ms defaultMajor hc)m own_member).
  destruct ho as[_[hl[_[hn _]]]];destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)as[_[hlps[hnp _]]];split;congruence.
Qed.
Lemma arguments_scope:forall a,In a(majorArgs(nth c(genClasses g)defaultMajor))->Scoped dep a.
Proof.
  rewrite gen_classes,arguments;intros a ha;destruct(PrefixRestoration.parameters_scoped _ _ _ _ _ context_run a ha).
  split;[rewrite gen_np;lia|assumption].
Qed.
Lemma images:RestoredTelescopeSyntax.ClosedImages(nestHoleImg ctx[]) /\
  RestoredTelescopeReading.SafeImages(hiAt ctx 0)dep(nestHoleImg ctx[]) /\
  FreeVariableReplacementReading.FreeImageLaw cval env phi(nestHoleImg ctx[])(hiAt ctx 0)dep(frame carrier)target.
Proof.
  pose proof(PrefixRestoration.images C M H cval env phi p cvs(Env_find env)ctx holes context_run
    u ids base carrier values enough_params former_apps)as hh;rewrite values_length in hh;exact hh.
Qed.
Lemma roots:forall row s,GeneratedSlotList.Matches ctx ids d row s->In row(GeneratedSlotList.rows x)->
  exists name levels ps,nestHoleImg ctx[](ctxNumParams ctx+RecursiveMinor.slotTarget s)=Some(mkAppN(EConst name levels)ps) /\
    majorNumParams(nth(fst(snd row))(genClasses g)defaultMajor)=length ps.
Proof.
  intros row s hm hr;rewrite gen_classes;apply(BlockPrefixBindings.matched_root p cvs(Env_find env)ctx holes context_run ctors ms own ids d row s).
  split;[exact hm|exact(strong_match row s hm hr)].
Qed.
Lemma own_motive:forall position,motiveSlot rd c=Some position->motives m=nth(genNumParams g+position)values(P.pt C M).
Proof.
  intros position hp;exact(BlockPrefixBindings.own_motive(P.pt C M)k g rd ms m c pos(cv_name(ctorVal x))ihmeta position allvalues
    gen_classes gen_slots coverage member_bound own_member slot_order minor_slot hp).
Qed.
Lemma slot_motives:forall row s,GeneratedSlotList.Matches ctx ids d row s->In row(GeneratedSlotList.rows x)->
  forall position,motiveSlot rd(fst(snd row))=Some position->
  motives(RecursiveMinor.slotTarget s)=nth(genNumParams g+position)values(P.pt C M).
Proof.
  intros[i[cls tele]]s hm hr position hp;cbn[fst snd]in hp|-*.
  destruct(GeneratedSlotList.rows_member _ _ _ _ hr)as[hi hk].
  destruct(ClassMotiveOrder.fields_before _ _ _ _ _ _ _ _ _ _ _ slot_order class_run minor_slot i cls tele hk)as[rpos[hrp hb]].
  rewrite hp in hrp;inversion hrp;subst rpos.
  apply(BlockPrefixBindings.motive_prefix(P.pt C M)k g rd ms(RecursiveMinor.slotTarget s)cls position dep allvalues
    gen_classes gen_slots coverage(proj1(proj2(proj2 hm)))(strong_match _ _ hm hr)hp);lia.
Qed.
Lemma parameter_fit:HoleMonotonicity.SpineFit cval env phi base pds ps.
Proof.
  assert(hnp:ctxNumParams ctx=InductiveBlocks.bs_nP rawp).
  { rewrite(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)))).
    exact(proj1(proj2(proj2(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ former_run)))). }
  destruct(InstalledMinorConstructor.first_opened _ _ _ _ _ context_run)as[first[opened[hfirst hopen]]].
  assert(hps:ps=firstn(genNumParams g)allvalues).
  { rewrite firstn_firstn,Nat.min_l by(rewrite <-gen_np;lia);rewrite gen_np;reflexivity. }
  unfold pds;rewrite hps,hnp.
  eapply(FrozenBlockParameters.constructor_parameters C M H initialenv env env' initialmodel model cval' phi ops
    former_growth growth defeq_initial types_initial defeq_current types_current rawp isRec cvs p first m former
    former_run hfirst former_member env0 name(ctxLps ctx)(length(ids m))sort prop large cv nf out sorts
    ltac:(rewrite <-hnp;exact ctor_run)g pre opened).
  - rewrite gen_np;exact hnp.
  - exact prefix_run.
  - rewrite gen_np,gen_params;exact hopen.
  - exact prefix_fit.
Qed.
Lemma constructor_read:forall xs,HoleMonotonicity.SpineFit cval env phi(frame carrier)(FlatBlockAccessibility.normalFields ctx d)xs->
  SpineModel.apps(interp cval' env' phi target(EConst(cv_name(ctorVal x))(majorLevels(nth c(genClasses g)defaultMajor))))
    (GeneratedMajorReading.parameterValues C M H cval' env' phi g c dep target++xs)=IndexedConstructors.injection C M w j xs.
Proof.
  intros xs hx;unfold GeneratedMajorReading.parameterValues;rewrite gen_classes,arguments,(proj2 class_parameters),
    (InstalledMinorConstructor.ctor_value _ _ _ _ _ _ _ _ _ class_run);cbn[fst].
  pose proof(PrefixRestoration.parameters_read C M H cval' env' phi p cvs(Env_find env)ctx holes context_run base values enough_params)as hp.
  rewrite values_length in hp;unfold ST in hp|-*;rewrite hp.
  exact(FrozenConstructorApplications.applications C M H cval cval' env env' ctx isorts ids data base pds m j(cv_name cv)
    (CICtor cv(ctxNumParams ctx)nf)member_bound ltac:(apply nth_error_Some;rewrite datum;discriminate)congr
    declared sort_declared indices_declared found levels assigned phi target ps d xs datum parameter_fit hx).
Qed.
Lemma result_read:forall fvs res,openPisAtFvars(ctorNumFields x)(ctorDeclared x)dep=Some(fvs,res)->forall xs,
  HoleMonotonicity.SpineFit cval env phi(frame carrier)(FlatBlockAccessibility.normalFields ctx d)xs->
  GeneratedMinorConclusion.indices C M H cval env phi g c dep(ctorNumFields x)res(HoleMonotonicity.consList xs target)=
  GeneratedMinorConclusion.resultArgs C M H cval env phi ctx w u ids params data m j xs.
Proof.
  intros fvs res ho xs hx;pose proof(ConstructorReturnReading.spineFit_length V ST cval env phi _ _ _ hx)as hl.
  unfold FlatBlockAccessibility.normalFields in hl;rewrite ConstructorFieldInvariants.readFields_length,<- (proj1(proj2 field_readings))in hl.
  unfold GeneratedMinorConclusion.indices;rewrite gen_classes,(proj1 class_parameters).
  unfold GeneratedMinorConclusion.resultArgs.
  assert(hr:nth_error(FlatBlockAccessibility.results ctx data m)j=Some(FlatBlockAccessibility.resultIndices ctx d))
    by(unfold FlatBlockAccessibility.results;rewrite nth_error_map,datum;reflexivity).
  rewrite(nth_error_nth _ _ []hr);exact(proj2(proj2(proj2 field_readings)fvs res ho)xs hl).
Qed.
Lemma fields_resolved:ResolvedBlockValues.FieldsResolve env(FlatBlockAccessibility.normalFields ctx d).
Proof.
  destruct resolved as[hp hi hf hr];apply(hf m member_bound);unfold FlatBlockAccessibility.fields;apply in_map;exact datum_in.
Qed.
Lemma results_resolved:ResolvedBlockValues.FieldsResolve env(FlatBlockAccessibility.resultIndices ctx d).
Proof.
  destruct resolved as[hp hi hf hr];specialize(hr m member_bound j).
  assert(hn:nth_error(FlatBlockAccessibility.results ctx data m)j=Some(FlatBlockAccessibility.resultIndices ctx d))
    by(unfold FlatBlockAccessibility.results;rewrite nth_error_map,datum;reflexivity).
  rewrite(nth_error_nth _ _ []hn)in hr;exact hr.
Qed.
Lemma result_shape:exists ty,getAppFn(FlatBlockAccessibility.datumResult d)=EFVar(ctxNumParams ctx+m)ty /\
  length(getAppArgs(FlatBlockAccessibility.datumResult d))=length(ids m).
Proof.
  exact(AcceptedConstructorReturn.accepted_block_return p cvs(Env_find env)ctx holes context_run ops env0 env cv nf former
    name m(length(ids m))sort prop large out sorts recorded d levels member ctor_run datum_match).
Qed.
Lemma walked:ctorWalked x=replaceFVars(nestHoleImg ctx[])
  (closeTelescope(FlatBlockAccessibility.datumNormals d)(hiAt ctx 0)(FlatBlockAccessibility.datumResult d)).
Proof.
  exact(proj2(proj2(ClassCtorFacts.classCtorOf_walked _ _ _ _ _ _ _ _ _ table(FlatRecordedData.record ctx(cv,nf)d)
    class_run table_subset table_unique table_entry eq_refl))).
Qed.
Theorem selected_member:nth dep allvalues(P.pt C M) ∈ˢ
  RecursiveMinor.minorType C M H cval env phi ctx w u ids params data slots(FlatRecursor.bound C M H ids motives)m j d.
Proof.
  destruct result_shape as[resty[hhead harity]].
  assert(hdecl:GeneratedMinorResolution.Resolves env(ctorDeclared x)).
  { exact(MinorDeclarationSupport.declared_resolves p cvs(Env_find env)ctx holes context_run ops env0 env name(ctxLps ctx)
      (ctxNumParams ctx)(length(ids m))sort prop large cv nf former out sorts ctor_run env' tys rd ms c x m ctors class_run own own_member). }
  assert(hwalk:GeneratedMinorResolution.Resolves env(ctorWalked x)).
  { exact(RecordedMinorResolution.walked_resolve ops env' p tys rd ms c(cv,nf)x table env ctx d(ctxNumParams ctx+m)resty
      class_run table_subset table_unique table_entry(BlockFormerLookups.block_resolves _ _ _ _ _ context_run)
      (MinorDeclarationSupport.block_parameters _ _ _ _ _ context_run env)fields_resolved results_resolved hhead). }
  destruct images as[hc[hs hl]].
  eapply GrowingMinorModel.selected_member with(classenv:=env')(ops:=ops)(g:=g)(c:=c)(x:=x)(pos:=pos)(rd:=rd)(ihmeta:=ihmeta)
    (p:=p)(tys:=tys)(ms:=ms)(ca:=(cv,nf))(f:=nestHoleImg ctx[])(values:=values)(pre:=pre)(allvalues:=allvalues);
    try eassumption.
  - exact lookup.
  - exact value_growth.
  - exact member_bound.
  - exact weak_matches.
  - exact(proj1(proj2 field_readings)).
  - exact walked.
  - exact(proj1 field_readings).
  - exact arguments_scope.
  - exact values_length.
  - exact roots.
  - exact own_motive.
  - exact slot_motives.
  - exists resty;exact hhead.
  - exact fields_resolved.
  - intros fvs res ho;exact(proj1(proj2(proj2 field_readings)fvs res ho)).
  - exact result_read.
  - exact constructor_read.
  - exact parameter_count.
  - reflexivity.
Qed.
Theorem computed_minor_member:forall cs,nth_error ctors m=Some cs->nth_error cs j=Some(cv,nf)->
  BlockPrefixBindings.minors(P.pt C M)g ctors allvalues m j ∈ˢ
  RecursiveMinor.minorType C M H cval env phi ctx w u ids
    (HoleMonotonicity.consList(firstn(ctxNumParams ctx)allvalues)base)data slots(FlatRecursor.bound C M H ids motives)m j d.
Proof.
  intros cs hcs hj;pose proof minor_slot as hm.
  rewrite(InstalledMinorConstructor.ctor_value _ _ _ _ _ _ _ _ _ class_run)in hm;cbn[fst]in hm.
  rewrite(BlockPrefixBindings.minor_value(P.pt C M)k g rd ms ctors m c pos cv nf j cs ihmeta allvalues
    gen_classes gen_slots coverage member_bound own_member hcs hj hm).
  pose proof selected_member as hv.
  assert(hps:ps=firstn(ctxNumParams ctx)allvalues).
  { rewrite firstn_firstn,Nat.min_l by(rewrite <-gen_np;lia);reflexivity. }
  unfold ST in hv|-*;rewrite hps in hv;exact hv.
Qed.
End Membership.
End AcceptedSelectedMinor.
Print Assumptions AcceptedSelectedMinor.selected_member.
Print Assumptions AcceptedSelectedMinor.computed_minor_member.
