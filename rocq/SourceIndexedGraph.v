(** Actual accepted source constructor checks discharge scope, grading,
    sizing and the payload/elimination regime for the original graph
    recursor. Foundation metatheory and the remaining explicit flat-data,
    assignment and generated-slot interfaces are preserved. Index universes
    and their proposition case are derived from the actual index checker. *)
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
  AcceptedMotiveModel FrozenBlockRecursor HoleAcc Access U4Slots AcceptedMinorModel SpineModel ConstructorDecoding IndexedCtor UnionRec RecursiveHypothesis AcceptedSingletonPrefix SingletonFrozenRecursor LargeConstructorGroups
  IndexedSingletonDecode AcceptedFormerInstall CheckedConstructorConditions AcceptedIndexBounds.
Import ListNotations.
Unset Implicit Arguments.
Module SourceIndexedGraph.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping FlatPositivityMono.
Section Minor.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env0 env1 env2:Env)(model0:EnvModel env0)(model1:EnvModel env1)(cval2:Name->(Name->nat)->V)
  (phi:Name->nat)(ops:CheckerOps)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)
  (ctx:NestCtx)(holes:list Expr)(g:ClassGen)(pre:list Expr)(indexRows:list(list Level))(ids:nat->list Expr)
  (dss:list(list FlatBlockAccessibility.CtorDatum))(base:nat->V).
Local Abbreviation isorts:=(AcceptedIndexBounds.level ctx indexRows).
Local Abbreviation data:=(fun m=>nth m dss []).
Local Abbreviation cval0:=(em_cval model0).
Local Abbreviation cval1:=(em_cval model1).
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
Lemma indices_declared:forall q,q<k->Level_allParamsDefined(ctxLps ctx)(isorts q)=true.
Proof. intros;apply AcceptedIndexBounds.level_defined. Qed.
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
Hypothesis whnf:WhnfTypeReading cval1 env1 phi ops.
Hypothesis arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Variables(formerTys:list Expr).
Hypothesis gen_types:genFormerTys g=formerTys.
Hypothesis former_types:resultMapM(classFormerTy env2 cvs)ms=ret formerTys.
Hypothesis index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).

Variables(checkedMembers:list(InductiveBlocks.MemberShape*ConstantVal))(checkedSorts:list(list(list Level)))
  (nested:bool)(block:list ConstantInfo)(generated:list(ConstantVal*(TargetMajor*list Expr))).
Hypothesis groups_run:checkBlockCtors ops env1 env1 p checkedMembers=ret(ctors,checkedSorts).
Hypothesis members_shape:map fst checkedMembers=InductiveBlocks.bs_members p.
Hypothesis gen_run:genRecCheck ops env2 p nested(ctxParams ctx)table rd initial cvs block=ret generated.
Hypothesis gen_level:genElim g=structElimLevel(InductiveBlocks.bs_elim p)(InductiveBlocks.bs_large p).
Hypothesis large_flag:large=InductiveBlocks.bs_large p.
Hypothesis infer_current:forall psi dep e ty,opInfer ops env1 dep e=ret ty->SourceClaims.Full env1 model1 psi dep e ty.
Hypothesis sort_current:forall psi dep ty l,opEnsureSort ops env1 dep ty=ret l->SourceClaims.Red env1 model1 psi dep ty(ESort l).
Hypothesis abs_run:checkAbsCtorSortsAll ops env1 ctx ctors outs=ret tt.
Hypothesis whnf_current:forall dep e nf,opWhnf ops env1 dep e=ret nf->SourceClaims.Red env1 model1 phi dep e nf.
Hypothesis index_run:checkBlockIdxSorts ops env1 p(combine(InductiveBlocks.bs_members p)cvs)=ret indexRows.
Lemma index_props:forall values,HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m,m<k->u phi m=0->TupleTowers.PropS C M(TupleTowers.teleOfFields C M H cval1 env1 phi
    (HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)(ids m)).
Hypothesis source_slots:forall m j d,m<k->nth_error(data m)j=Some d->forall c cs cv nf recorded x,
  nth_error ctors m=Some cs->nth_error cs j=Some(cv,nf)->majorMember(nth c ms defaultMajor)=Some m->ConstructorDataExtraction.DatumMatches ops env1 ctx holes(cv,nf)recorded d->
  classCtorOf ops env2 p(map cv_type cvs)rd ms c(cv,nf)=ret x->
  Forall2(GeneratedSlotModel.Matches ctx ids d ms)(GeneratedSlotList.rows x)(slots m j).
Proof.
  intros values hv m hm hz;eapply AcceptedIndexBounds.propositions with(env0:=env0)(model0:=model0)(rawp:=rawp)(p:=p)
    (isRec:=isRec)(cvs:=cvs)(holes:=holes)(g:=g);eassumption.
Qed.
Lemma scoped:forall m,m<k->forall d,In d(data m)->Scoped(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Proof.
  intros m hm d hd;eapply CheckedConstructorConditions.scoped with(env0:=env0)(model0:=model0)(rawp:=rawp)(p:=p)
    (isRec:=isRec)(cvs:=cvs)(holes:=holes)(ids:=ids)(ctors:=ctors)(outs:=outs)(sortss:=sortss)(prop:=prop)(large:=large);
    try eassumption;[exact(infer_current phi)|exact(sort_current phi)].
Qed.
Lemma graded:forall values,HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m,m<k->forall d,In d(data m)->GradedOn cval1 env1 phi
    (MemberHoleFrames.accRel C M H cval1 env1 phi(w phi)k(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base))
    (hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Proof.
  intros values hv m hm d hd;eapply CheckedConstructorConditions.graded with(env0:=env0)(model0:=model0)(rawp:=rawp)(p:=p)
    (isRec:=isRec)(cvs:=cvs)(holes:=holes)(g:=g)(ctors:=ctors)(outs:=outs)(sortss:=sortss)(prop:=prop)(large:=large);
    try eassumption;[exact(infer_current phi)|exact(sort_current phi)].
Qed.
Lemma sized:forall values,HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m,m<k->forall d,In d(data m)->FlatTelescopeAccessibility.FieldsBoundOn C M H cval1 env1 phi(w phi)
    (MemberHoleFrames.accRel C M H cval1 env1 phi(w phi)k(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base))
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(FlatBlockAccessibility.datumInputs d)).
Proof.
  intros values hv m hm d hd;eapply CheckedConstructorConditions.sized with(env0:=env0)(model0:=model0)(rawp:=rawp)(p:=p)
    (isRec:=isRec)(cvs:=cvs)(holes:=holes)(g:=g)(ctors:=ctors)(outs:=outs)(sortss:=sortss)(prop:=prop)(large:=large);
    try eassumption;[exact(infer_current phi)|exact(sort_current phi)].
Qed.
Lemma ctor_count:length ctors=k.
Proof.
  destruct(ConstructorGroupFacts.checkBlockCtors_items _ _ _ _ _ _ _ groups_run)as[he hrows].
  rewrite he,length_map,<-length_map with(f:=@fst InductiveBlocks.MemberShape ConstantVal),members_shape.
  rewrite(proj1(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run));unfold InductiveBlocks.memberNames;rewrite length_map;reflexivity.
Qed.
Lemma context_sort:ctxSort ctx=InductiveBlocks.bs_resSort p.
Proof.
  pose proof context_run as hc;unfold blockNestCtx in hc;
    apply bind_ok in hc as[cv[hcv hc]];apply bind_ok in hc as[[ps tail][hp hc]];apply bind_ok in hc as[hs[hh hc]];
    inversion hc;reflexivity.
Qed.
Lemma decoder_regime:forall values,HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  Level_eval phi(genElim g)=0 \/ w phi<>0 \/
  IndexedSingletonDecode.Conditions C M H cval1 env1 phi(w phi)k(u phi)
    (MemberHoleFrames.indices C M H cval1 env1 phi(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base))
    (MemberHoleFrames.frame C M H cval1 env1 phi k(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base))
    (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data)
    (fun m=>length(ids m))(fun m=>TupleTowers.teleOfFields C M H cval1 env1 phi
      (HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)(ids m)).
Proof.
  pose proof indices_declared as hidxdecl;pose proof index_props as hidxprops;pose proof scoped as hscope;pose proof graded as hgrade;pose proof sized as hsize.
  intros values hv;destruct(Nat.eq_dec(Level_eval phi(genElim g))0)as[hz|hn];[left;exact hz|right].
  destruct(Nat.eq_dec(w phi)0)as[hz|hnw];[right|left;exact hnw].
  assert(hlarge:InductiveBlocks.bs_large p=true).
  { rewrite gen_level in hn;unfold structElimLevel in hn;destruct(InductiveBlocks.bs_large p);[reflexivity|contradiction]. }
  assert(hl:large=true)by(congruence).
  eapply AcceptedSingletonPrefix.conditions with(env0:=env0)(model0:=model0)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)
    (holes:=holes)(g:=g)(pre:=pre)(isorts:=isorts)(ctors:=ctors)(sortss:=sortss)
    (outs:=fun m=>nth m outs[])(prop:=prop);try eassumption.
  - exact ctor_count.
  - intros m cs hc;rewrite <-hl;exact(ctor_runs m cs hc).
  - intros m cs hc;exact(ConstructorBatchFacts.group_matches _ _ _ _ _ _ _ alignment m cs hc).
  - intros cs hcs;apply(LargeConstructorGroups.counts _ _ _ _ _ _ _ groups_run members_shape
      _ _ _ _ _ _ _ _ _ _ gen_run hlarge phi);[rewrite <-context_sort;exact hz|exact hcs].
Qed.
Theorem graph_value_mem:forall m,m<k->
  FrozenBlockRecursor.value C M H cval1 cval2 env1 env2 phi ctx(w phi)(u phi)ids data base
    (FlatTelescopeAccessibility.readFields 0 pre)(Level_eval phi(genElim g))
    (BlockPrefixPositions.motivePos g)(BlockPrefixPositions.minorPos g ctors)slots m ∈ˢ
  FrozenBlockRecursor.type C M H cval1 cval2 env1 env2 phi ctx(w phi)(u phi)ids data base
    (FlatTelescopeAccessibility.readFields 0 pre)(BlockPrefixPositions.motivePos g)m.
Proof.
  pose proof indices_declared as hidxdecl;pose proof index_props as hidxprops;pose proof scoped as hscope;pose proof graded as hgrade;pose proof sized as hsize.
  intros m hm;eapply SingletonFrozenRecursor.value_mem with(ops:=ops);try eassumption.
  - intros q hq d hd;exact(ConstructorBatchFacts.data_checked _ _ _ _ _ _ _ alignment q d hd).
  - eapply AcceptedMinorModel.slots_checked with(ctors:=ctors)(outs:=outs)(g:=g)(initial:=initial)(cvs:=cvs);eassumption.
  - eapply AcceptedMinorModel.motives_typed with(env0:=env0)(model0:=model0)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)
      (holes:=holes)(ctors:=ctors)(rd:=rd)(ms:=ms)(formerTys:=formerTys)(initial:=initial);eassumption.
  - eapply AcceptedMinorModel.members with(env0:=env0)(model0:=model0)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)
      (holes:=holes)(sortss:=sortss)(rd:=rd)(ms:=ms)(initial:=initial)(outs:=outs)(prop:=prop)(large:=large);eassumption.
  - exact decoder_regime.
Qed.
Theorem full_rule:forall m values xs x e,
  HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  HoleMonotonicity.SpineFit cval1 env1 phi(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)(ids m)xs->
  x ∈ˢ P.app C M(FrozenBlockRecursor.carrier C M H cval1 env1 phi ctx(w phi)(u phi)ids data base values m)(TupleTowers.tupW C M(u phi m)xs)->
  ConstructorDecoding.Dec C M H cval1 env1 phi(w phi)k(u phi)
    (MemberHoleFrames.indices C M H cval1 env1 phi(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base))
    (MemberHoleFrames.frame C M H cval1 env1 phi k(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base))
    (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data)
    (UnionRecursion.tagged C M m(TupleTowers.tupW C M(u phi m)xs)x)e->
  SpineModel.apps(FrozenBlockRecursor.value C M H cval1 cval2 env1 env2 phi ctx(w phi)(u phi)ids data base
    (FlatTelescopeAccessibility.readFields 0 pre)(Level_eval phi(genElim g))(BlockPrefixPositions.motivePos g)(BlockPrefixPositions.minorPos g ctors)slots m)
    (values++xs++[x])=
  RecursiveMinor.step C M H cval1 env1 phi ctx(w phi)(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)data slots
    (FrozenBlockRecursor.minors C M(BlockPrefixPositions.minorPos g ctors)values)e
    (P.graph C(FrozenBlockRecursor.recursor C M H cval1 env1 phi ctx(w phi)(u phi)ids data base(Level_eval phi(genElim g))
      (BlockPrefixPositions.motivePos g)(BlockPrefixPositions.minorPos g ctors)slots values)
      (RecursiveHypothesis.pred C M H cval1 env1 phi ctx(w phi)(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)data e)).
Proof.
  pose proof indices_declared as hidxdecl;pose proof index_props as hidxprops;pose proof scoped as hscope;pose proof graded as hgrade;pose proof sized as hsize.
  intros m values xs x e hv hx hmem hdec.
  eapply SingletonFrozenRecursor.full_rule with(ops:=ops);try eassumption.
  - intros q hq d hd;exact(ConstructorBatchFacts.data_checked _ _ _ _ _ _ _ alignment q d hd).
  - eapply AcceptedMinorModel.slots_checked with(ctors:=ctors)(outs:=outs)(g:=g)(initial:=initial)(cvs:=cvs);eassumption.
  - eapply AcceptedMinorModel.motives_typed with(env0:=env0)(model0:=model0)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)
      (holes:=holes)(ctors:=ctors)(rd:=rd)(ms:=ms)(formerTys:=formerTys)(initial:=initial);eassumption.
  - eapply AcceptedMinorModel.members with(env0:=env0)(model0:=model0)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)
      (holes:=holes)(sortss:=sortss)(rd:=rd)(ms:=ms)(initial:=initial)(outs:=outs)(prop:=prop)(large:=large);eassumption.
  - exact decoder_regime.
Qed.
Theorem stored_value_mem:forall c m ty,majorMember(nth c ms defaultMajor)=Some m->m<k->
  classGenRecTy g c=Some ty->genPrefix g=pre->ConstructorU4Slots.FieldsScoped 0 pre->
  FrozenBlockRecursor.value C M H cval1 cval2 env1 env2 phi ctx(w phi)(u phi)ids data base
    (FlatTelescopeAccessibility.readFields 0 pre)(Level_eval phi(genElim g))
    (BlockPrefixPositions.motivePos g)(BlockPrefixPositions.minorPos g ctors)slots m ∈ˢ interp cval2 env2 phi base ty.
Proof.
  pose proof indices_declared as hidxdecl;pose proof index_props as hidxprops;pose proof scoped as hscope;pose proof graded as hgrade;pose proof sized as hsize.
  intros c m ty hc hm ht hp hsc.
  assert(hsig:interp cval2 env2 phi base ty=FrozenBlockRecursor.type C M H cval1 cval2 env1 env2 phi ctx(w phi)(u phi)ids data base
    (FlatTelescopeAccessibility.readFields 0 pre)(BlockPrefixPositions.motivePos g)m).
  { eapply AcceptedMotiveModel.signature with(env0:=env0)(model0:=model0)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)
      (holes:=holes)(ctors:=ctors)(rd:=rd)(ms:=ms)(tys:=formerTys)(initial:=initial)(table:=table);eassumption. }
  rewrite hsig;exact(graph_value_mem m hm).
Qed.
End Minor.
End SourceIndexedGraph.
Print Assumptions SourceIndexedGraph.graph_value_mem.
Print Assumptions SourceIndexedGraph.full_rule.
Print Assumptions SourceIndexedGraph.stored_value_mem.
