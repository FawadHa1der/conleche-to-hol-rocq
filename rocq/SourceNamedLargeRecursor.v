(** Install a generated flat recursor as an actual named environment
    value. Membership is obtained from the constructed frozen graph and
    source readings, rather than a supplied value/type conclusion. The
    stored RHS reduction contracts are a separate obligation; CIRec has
    no definition body, and this module does not assert an iota law. *)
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
  AcceptedMotiveModel FrozenBlockRecursor HoleAcc Access U4Slots
  AcceptedMinorModel FrozenRecursorInvariance GeneratedDeclarationTyping EnvExtend BlockRecursorFacts GrowingReading SourceFrame SourceFramedReading SourceFrozenInvariance SourceAcceptedLargeGraph.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNamedLargeRecursor.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping FlatPositivityMono.
Section Minor.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env0 env1 env2:Env)(model0:EnvModel env0)(model1:EnvModel env1)(model2:EnvModel env2)
  (ops:CheckerOps)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)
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
Hypothesis defeq:forall phi dep a b,opDefEq ops env0 dep a b=ret true->SourceClaims.DefEq env0 model0 phi dep a b.
Hypothesis types:forall phi cv,checkConstantVal ops env0 cv=ret tt->forall rho,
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
Hypothesis defeq_current:forall phi dep a b,opDefEq ops env1 dep a b=ret true->SourceClaims.DefEq env1 model1 phi dep a b.
Hypothesis types_current:forall phi cv,checkConstantVal ops env1 cv=ret tt->forall rho,
  WellDenoted cval1 env1 phi rho(cv_type cv) /\ IsTy(interp cval1 env1 phi rho(cv_type cv)).
Hypothesis normal:forall phi dep e nf,opWhnf ops env1 dep e=ret nf->SourceClaims.Red env1 model1 phi dep e nf.
Lemma normal_frame:forall dep e nf,SourceFrame.Frame dep e->opWhnf ops env1 dep e=ret nf->SourceFrame.Frame dep nf.
Proof. intros dep e nf hf hr;exact(proj1(normal(fun _=>0)dep e nf hr hf)). Qed.
Hypothesis framed:forall m,m<k->forall d,In d(data m)->SourceFrame.Frame(hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Hypothesis annotated:forall phi values,HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m,m<k->forall d,In d(data m)->SourceFramedReading.On env1 model1 phi
    (MemberHoleFrames.accRel C M H cval1 env1 phi(w phi)k(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base))
    (hiAt ctx 0)(FlatBlockAccessibility.datumCrest d).
Hypothesis index_props:forall phi values,HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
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
Hypothesis sized:forall phi values,HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m,m<k->forall d,In d(data m)->FlatTelescopeAccessibility.FieldsBoundOn C M H cval1 env1 phi(w phi)
    (MemberHoleFrames.accRel C M H cval1 env1 phi(w phi)k(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base))
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(FlatBlockAccessibility.datumInputs d)).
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
Hypothesis prefix_eq:genPrefix g=pre.
Hypothesis prefix_scope:ConstructorU4Slots.FieldsScoped 0 pre.
Hypothesis infer_calls:forall phi e ty,opInfer ops env2 0 e=ret ty->SourceClaims.Full env2 model2 phi 0 e ty.
Hypothesis sort_calls:forall phi ty u,opEnsureSort ops env2 0 ty=ret u->SourceClaims.Red env2 model2 phi 0 ty(ESort u).
Variables(c m:nat)(rc:InductiveBlocks.RecShape)(incoming cv:ConstantVal)(storedRules:list RecRule).
Hypothesis own_member:majorMember(nth c ms defaultMajor)=Some m.
Hypothesis member:m<k.
Hypothesis type_run:classRecTyOk ops env2 g(InductiveBlocks.blockK p)rc incoming c=ret cv.
Definition value phi:=FrozenBlockRecursor.value C M H cval1 cval2 env1 env2 phi ctx(w phi)(u phi)ids data base
  (FlatTelescopeAccessibility.readFields 0 pre)(Level_eval phi(genElim g))
  (BlockPrefixPositions.motivePos g)(BlockPrefixPositions.minorPos g ctors)slots m.
Definition info:=CIRec cv(InductiveBlocks.rs_mI rc)(InductiveBlocks.rs_rP rc)storedRules.
Lemma constant_checked:BlockRecursorFacts.ConstantChecked ops env2 cv.
Proof.
  destruct(BlockRecursorFacts.classRecTyOk_generated ops env2 g(InductiveBlocks.blockK p)rc incoming c cv type_run)
    as[h1[h2[h3[h4[h5[h6[hc h8]]]]]]];exact hc.
Qed.
Lemma type_generated:classGenRecTy g c=Some(cv_type cv).
Proof.
  destruct(BlockRecursorFacts.classRecTyOk_generated ops env2 g(InductiveBlocks.blockK p)rc incoming c cv type_run)
    as[h1[h2[h3[h4[h5[ht h7]]]]]];exact ht.
Qed.
Lemma data_checked:forall q,q<k->forall d,In d(data q)->FlatBlockAccessibility.DatumChecked ops env1 ctx d.
Proof. intros q hq d hd;exact(ConstructorBatchFacts.data_checked _ _ _ _ _ _ _ alignment q d hd). Qed.
Lemma slots_checked:forall q j d,q<k->nth_error(data q)j=Some d->Forall(RecursiveMinor.SlotOk ctx ids d)(slots q j).
Proof.
  eapply AcceptedMinorModel.slots_checked with(ctors:=ctors)(outs:=outs)(g:=g)(initial:=initial)(cvs:=cvs);eassumption.
Qed.
Lemma value_congr:forall phi phi',(forall n,phi n=phi' n)->value phi=value phi'.
Proof.
  intros phi phi' he;unfold value.
  eapply SourceFrozenInvariance.value_phi_congr with(ops:=ops);try eassumption.
  - exact(em_cval_congr model1).
  - exact(em_cval_congr model2).
  - exact normal_frame.
  - exact data_checked.
  - exact slots_checked.
Qed.
Lemma value_mem:forall phi rho,value phi ∈ˢ interp cval2 env2 phi rho(cv_type cv).
Proof.
  intros phi rho;assert(hmem:value phi ∈ˢ interp cval2 env2 phi base(cv_type cv)).
  { unfold value;eapply SourceAcceptedLargeGraph.stored_value_mem with(env0:=env0)(model0:=model0)(rawp:=rawp)(p:=p)(isRec:=isRec)(cvs:=cvs)
      (holes:=holes)(sortss:=sortss)(rd:=rd)(ms:=ms)(initial:=initial)(outs:=outs)(prop:=prop)(large:=large)
      (formerTys:=formerTys)(checkedMembers:=checkedMembers)(checkedSorts:=checkedSorts)(nested:=nested)(block:=block)(generated:=generated);try eassumption.
    - exact(defeq phi).
    - exact(types phi).
    - exact(defeq_current phi).
    - exact(types_current phi).
    - exact(normal phi).
    - exact(annotated phi).
    - exact(index_props phi).
    - exact(sized phi).
    - exact type_generated. }
  destruct constant_checked as[_[_[_[hb rest]]]].
  rewrite(interp_closed cval2 env2 phi(cv_type cv)base rho hb)in hmem;exact hmem.
Qed.
Definition installed:EnvModel(mkEnv(info::env_consts env2)(env_tables env2)).
Proof.
  apply(extend_EnvModel_general env2 model2 info value).
  - exact(proj1 constant_checked).
  - exact value_congr.
  - intros phi rho;destruct(GeneratedDeclarationTyping.type_sound env2 model2 ops infer_calls sort_calls cv constant_checked phi rho)as[hw ht].
    split;[exact hw|split;[exact ht|exact(value_mem phi rho)]].
  - intros v hv;discriminate.
  - intro he;change(cv_name cv=falseName)in he;exfalso.
    pose proof(proj1(proj2 constant_checked))as hr;rewrite he in hr;vm_compute in hr;discriminate.
  - intro he;change(cv_name cv=emptyName)in he;exfalso.
    pose proof(proj1(proj2 constant_checked))as hr;rewrite he in hr;vm_compute in hr;discriminate.
  - intro he;change(cv_name cv=eqName)in he;exfalso.
    pose proof(proj1(proj2 constant_checked))as hr;rewrite he in hr;vm_compute in hr;discriminate.
Defined.
Theorem growth:EnvironmentGrowth.Grows env2 cval2(mkEnv(info::env_consts env2)(env_tables env2))(em_cval installed).
Proof. apply EnvironmentGrowth.grows_step;[constructor|exact(proj1 constant_checked)]. Qed.
Theorem assigned:forall phi,em_cval installed(cv_name cv)phi=value phi.
Proof. intro phi;change(extend_cval cval2(cv_name cv)value(cv_name cv)phi=value phi);apply extend_cval_same. Qed.
Definition install_after env'(model':EnvModel env')
  (growth:EnvironmentGrowth.Grows env2 cval2 env'(em_cval model'))
  (fresh:Env_find env'(cv_name cv)=None):EnvModel(mkEnv(info::env_consts env')(env_tables env')).
Proof.
  apply(extend_EnvModel_general env' model' info value fresh).
  - exact value_congr.
  - intros phi rho;change(WellDenoted(em_cval model')env' phi rho(cv_type cv) /\
      IsTy(interp(em_cval model')env' phi rho(cv_type cv)) /\ value phi ∈ˢ interp(em_cval model')env' phi rho(cv_type cv)).
    destruct(GeneratedDeclarationTyping.type_sound env2 model2 ops infer_calls sort_calls cv constant_checked phi rho)as[hw ht].
    destruct(GrowingReading.typed env2 cval2 env'(em_cval model')growth phi(cv_type cv)rho hw)as[he hw'];
      split;[exact hw'|rewrite he;split;[exact ht|exact(value_mem phi rho)]].
  - intros v hv;discriminate.
  - intro he;change(cv_name cv=falseName)in he;exfalso.
    pose proof(proj1(proj2 constant_checked))as hr;rewrite he in hr;vm_compute in hr;discriminate.
  - intro he;change(cv_name cv=emptyName)in he;exfalso.
    pose proof(proj1(proj2 constant_checked))as hr;rewrite he in hr;vm_compute in hr;discriminate.
  - intro he;change(cv_name cv=eqName)in he;exfalso.
    pose proof(proj1(proj2 constant_checked))as hr;rewrite he in hr;vm_compute in hr;discriminate.
Defined.
Theorem growth_after:forall env' model' growth fresh,
  EnvironmentGrowth.Grows env'(em_cval model')(mkEnv(info::env_consts env')(env_tables env'))
    (em_cval(install_after env' model' growth fresh)).
Proof. intros;apply EnvironmentGrowth.grows_step;[constructor|exact fresh]. Qed.
Theorem assigned_after:forall env' model' growth fresh phi,
  em_cval(install_after env' model' growth fresh)(cv_name cv)phi=value phi.
Proof. intros;change(extend_cval(em_cval model')(cv_name cv)value(cv_name cv)phi=value phi);apply extend_cval_same. Qed.
End Minor.
End SourceNamedLargeRecursor.
Print Assumptions SourceNamedLargeRecursor.installed.
Print Assumptions SourceNamedLargeRecursor.growth.
Print Assumptions SourceNamedLargeRecursor.install_after.
