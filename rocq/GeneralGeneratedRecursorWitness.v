(** The accepted generated-recursors stage keeps the concrete slot
    correspondence with its exact finite named assignments. This is the
    witness needed to prove and persist newly installed runtime rules. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockHoleFacts FormerCheckFacts FormerLookupFacts
  ConstructorGroupFacts CtorDataExtraction FlatBlockAccess FlatRecordedData HoleAcc RecursiveMinor U4Slots
  AcceptedIndexBounds AcceptedMotiveRange CurriedFormerInstall CurriedConstructorInstall SourceFrame SourceScopes SourceInstalledInvariant SourceResolveStored SourceResolveMajor SourceResolveSyntax GeneralRecursorWitnessStage
  SourceLargeRecursorBatch SourceRecursorWitness SourceFlatPrefixScope CoreKnot EnvironmentGrowth.
From ConLeche Require Import GeneratedSlotModel GeneratedSlotList.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralGeneratedRecursorWitness.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Module B:=InductiveBlocks.
Module S:=GeneralRecursorWitnessStage.
Module W:=SourceRecursorWitness.
Section Stage.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env0 env1:Env)(model0:EnvModel env0)(mode:CheckMode)(fuel:nat)
  (rawp p:B.BlockShape)(cvs:list ConstantVal)(ctx:NestCtx)(holes:list Expr)
  (indexRows:list(list Level))(ctors:list(list(ConstantVal*nat)))(outs:list(list(list NestFieldKind*Expr)))
  (dss:list(list FlatBlockAccessibility.CtorDatum))(sortss:list(list(list Level)))(sourceNp:nat)(sourceDecl:list ConstantInfo).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Local Abbreviation isRec:=(B.blockRawRec rawp).
Local Abbreviation ids:=(fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m cvs B.defaultCV)).
Local Abbreviation isorts:=(AcceptedIndexBounds.level ctx indexRows).
Local Abbreviation base:=(fun _:nat=>P.empty C M).
Hypothesis shape_run:B.blockShape sourceNp sourceDecl=Some rawp.
Hypothesis block_run:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis names_unique:NoDup(ctxNames ctx).
Hypothesis ctor_unique:Name_nodup(map(fun ca=>cv_name(fst ca))(concat ctors))=true.
Hypothesis old:SourceInstalledInvariant.Holds C M H env0 model0.
Hypothesis verified:verifiedChecks mode=true.
Hypothesis alignment:ConstructorDataExtraction.ListTriple
  (ConstructorDataExtraction.ListTriple(ConstructorDataExtraction.DatumMatches ops env1 ctx holes))ctors outs dss.
Hypothesis groups_run:checkBlockCtors ops env1 env1 p(combine(B.bs_members p)cvs)=ret(ctors,sortss).
Hypothesis abs_run:checkAbsCtorSortsAll ops env1 ctx ctors outs=ret tt.
Hypothesis old_stored:SourceResolveStored.Stored env0.
Hypothesis old_heads:SourceResolveMajor.Installed env0.
Hypothesis old_projections:SourceResolveSyntax.Projections env0.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)
  (TreeMeta:P.Meta(Accessibility.BT V)).
Definition model1:=S.model1 C M H env0 env1 model0 mode fuel rawp p cvs ctx holes indexRows dss
  block_run context_run names_unique old verified.
Definition env2:=B.consBlockCtors(ctxNumParams ctx)ctors env1.
Definition stage:=S.stage12 C M H env0 env1 model0 mode fuel rawp p cvs ctx holes indexRows ctors outs dss sortss sourceNp sourceDecl
  shape_run block_run context_run names_unique ctor_unique old verified alignment groups_run abs_run old_stored old_heads old_projections OccChoice TupleExt TreeMeta.
Definition model2:EnvModel env2:=projT1 stage.
Lemma growth01:EnvironmentGrowth.Grows env0(em_cval model0)env1(em_cval model1).
Proof. apply S.growth01. Qed.
Lemma growth12:EnvironmentGrowth.Grows env1(em_cval model1)env2(em_cval model2).
Proof. exact(proj1(projT2 stage)). Qed.
Lemma former_values:forall m name,nth_error(ctxNames ctx)m=Some name->forall phi,
  em_cval model1 name phi=CurriedFormerInstallation.curried C M H(em_cval model0)env0 phi ctx
    (Level_eval phi(ctxSort ctx))(fun q=>Level_eval phi(isorts q))ids(fun q=>nth q dss[])base
    (AcceptedMotiveRange.parameters cvs ctx m)m.
Proof. apply S.assignments. Qed.
Lemma constructor_values:forall m cs,nth_error ctors m=Some cs->forall j cv nf,nth_error cs j=Some(cv,nf)->
  Env_find env2(cv_name cv)=Some(CICtor cv(ctxNumParams ctx)nf) /\forall phi,
  em_cval model2(cv_name cv)phi=CurriedConstructorInstallation.curried C M H(em_cval model1)env1 phi ctx
    (Level_eval phi(ctxSort ctx))(fun q=>Level_eval phi(isorts q))ids(fun q=>nth q dss[])base
    (FormerCheckFacts.parameters(ctxNumParams ctx)cv)m j.
Proof. exact(proj2(projT2 stage)). Qed.
Lemma np:ctxNumParams ctx=B.bs_nP p.
Proof. exact(proj1(proj2(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)))). Qed.
Lemma count:length ctors=length(ctxNames ctx).
Proof.
  rewrite(proj1(ConstructorGroupFacts.checkBlockCtors_items _ _ _ _ _ _ _ groups_run)),length_map,length_combine.
  pose proof(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ block_run context_run)as hn.
  destruct(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ block_run)as[hraw[hmem more]].
  pose proof(f_equal(@length Name)hraw)as hl;unfold B.memberNames in hl;rewrite !length_map,<-hmem in hl.
  rewrite <-hn,length_map,hl,Nat.min_id;reflexivity.
Qed.
Variables(rd:ClassRead)(initial:list TargetMajor)(nested:bool)(block:list ConstantInfo)
  (out:list(ConstantVal*(TargetMajor*list Expr))).
Hypothesis classes_run:checkBlockClasses ops env1 p(ctxParams ctx)ctors=ret(rd,initial).
Hypothesis generated:genRecCheck ops env2 p nested(ctxParams ctx)(FlatRecordedData.block ctx ctors dss)rd initial cvs block=ret out.
Hypothesis flat_targets:forall rc,In rc(B.bs_recs p)->B.rs_tgt rc<B.blockK p.
Hypothesis index_run:checkBlockIdxSorts ops env1 p(combine(B.bs_members p)cvs)=ret indexRows.
Lemma scope:forall g pre gens,
  W.Facts ops env2 p nested(ctxParams ctx)(FlatRecordedData.block ctx ctors dss)rd initial cvs block out g pre gens->
  ConstructorU4Slots.FieldsScoped 0 pre.
Proof.
  intros g pre gens hf;destruct hf as[hp hs hk he hparams hnp hslots hlevel hnorm hctors hcount htys hpre hprefix htypes hrules].
  eapply SourceFlatPrefixScope.batch_scope with(ops:=ops)(env0:=env0)(env1:=env1)(rawp:=rawp)(p:=p)(isRec:=isRec)
    (cvs:=cvs)(ctx:=ctx)(holes:=holes)(ctors:=ctors)(outs:=outs)(dss:=dss)(ids:=ids)(sort:=ctxSort ctx)
    (prop:=B.bs_isProp p)(large:=B.bs_large p)(sortss:=fun m=>nth m sortss[])(rd:=rd)(initial:=initial)
    (ms:=genClasses g)(g:=g)(tys:=genFormerTys g)(gens:=gens)(incoming:=map B.rs_cvR(B.bs_recs p))(classes:=readClasses rd);
    try rewrite <-np;try eassumption;try reflexivity.
  - exact(SourceInstalledInvariant.scoped C M H env0 model0 old).
  - exact(S.ctor_runs env0 env1 mode fuel rawp p cvs ctx holes ctors sortss block_run context_run groups_run).
  - exact count.
  - intros d e nf hfr hr;exact(proj1(S.normal_frames C M H env0 env1 model0 mode fuel rawp p cvs ctx holes indexRows
      ctors outs dss sortss sourceNp sourceDecl shape_run block_run context_run names_unique old verified alignment groups_run d e nf hr hfr)).
  - intros m hm d hd;exact(S.raw_framed C M H env0 env1 model0 mode fuel rawp p cvs ctx holes indexRows ctors outs dss sortss sourceNp sourceDecl
      shape_run block_run context_run names_unique old verified alignment groups_run m d hd).
Qed.
Theorem installed:exists g pre gens,
  W.Facts ops env2 p nested(ctxParams ctx)(FlatRecordedData.block ctx ctors dss)rd initial cvs block out g pre gens /\
  exists sss:list(list(list RecursiveMinor.Slot)),
  (forall m j d,m<length(ctxNames ctx)->nth_error(nth m dss[])j=Some d->forall c cs cv nf recorded x,
    nth_error ctors m=Some cs->nth_error cs j=Some(cv,nf)->majorMember(nth c (genClasses g) defaultMajor)=Some m->
    ConstructorDataExtraction.DatumMatches ops env1 ctx holes(cv,nf)recorded d->
    classCtorOf ops env2 p(map cv_type cvs)rd (genClasses g) c(cv,nf)=ret x->
    Forall2(GeneratedSlotModel.Matches ctx ids d(genClasses g))(GeneratedSlotList.rows x)(nth j(nth m sss[])[])) /\
    SourceLargeRecursorBatch.Result C M H env1 env2 model1 model2 p ctx g pre isorts ids dss base ctors
      (fun m j=>nth j(nth m sss[])[])env2 model2 0 out.
Proof.
  destruct(W.extract _ _ _ _ _ _ _ _ _ _ _ generated)as[g[pre[gens hf]]].
  exists g,pre,gens;split;[exact hf|].
  pose proof(scope g pre gens hf)as hscope.
  destruct hf as[hp hs hk he hparams hnp hslots hlevel hnorm hctors hcount htys hpre hprefix htypes hrules].
  eapply S.recursors_installed with(env0:=env0)(model0:=model0)(rawp:=rawp)(cvs:=cvs)(holes:=holes)
    (outs:=outs)(checkedSorts:=sortss)(sourceNp:=sourceNp)(sourceDecl:=sourceDecl)(rd:=rd)(initial:=initial)
    (ms:=genClasses g)(formerTys:=genFormerTys g)(block:=block)(gens:=gens)(nested:=nested);
    try eassumption;try reflexivity.
  - rewrite np;exact hnp.
Qed.
Theorem growing_from_constructors:exists final:EnvModel(consBlockRecsT(Env_find env2)p 0 out env2),
  EnvironmentGrowth.Grows env2(em_cval model2)(consBlockRecsT(Env_find env2)p 0 out env2)(em_cval final).
Proof.
  destruct installed as[g[pre[gens[hf[sss[hslots[final[hgrowth hvalues]]]]]]]].
  exists final;exact hgrowth.
Qed.
Theorem growing:exists final:EnvModel(consBlockRecsT(Env_find env2)p 0 out env2),
  EnvironmentGrowth.Grows env0(em_cval model0)(consBlockRecsT(Env_find env2)p 0 out env2)(em_cval final).
Proof.
  destruct installed as[g[pre[gens[hf[sss[hslots[final[hgrowth hvalues]]]]]]]].
  exists final;eapply EnvironmentGrowth.grows_trans;[|exact hgrowth].
  exact(S.growth C M H env0 env1 model0 mode fuel rawp p cvs ctx holes indexRows ctors outs dss sortss sourceNp sourceDecl
    shape_run block_run context_run names_unique ctor_unique old verified alignment groups_run abs_run old_stored old_heads old_projections OccChoice TupleExt TreeMeta).
Qed.
End Stage.
End GeneralGeneratedRecursorWitness.
Print Assumptions GeneralGeneratedRecursorWitness.installed.
Print Assumptions GeneralGeneratedRecursorWitness.growing.
