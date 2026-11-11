(** Accepted graph carriers supply presentations, strict positive
    fibers and the exact K decoder. All contextual readings and field
    bounds are derived from the same retained block construction. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity BlockRecCheck BlockTail OpenTyping FlatPosMono HoleMono HoleFrame HoleAcc FlatTeleAcc
  FlatBlockAccess FlatBlockValues CtorDataExtraction FormerCheckFacts FormerLookupFacts ConstructorGroupFacts
  ConstructorBatchFacts AcceptedMotiveRange AcceptedIndexBounds CurriedFormerInstall CurriedConstructorInstall
  SourceFlatPassWitness GeneralBlockConstruction GeneralBlockReadings SourceInstalledInvariant SourceInstalledResolution
  SourceServices SourceDeclaration SourceClaims CoreKnot SourceProjectionTypes SourceProjectionReading SourceProjectionInvariant
  SourceStructureRows SourceStructureFormer SourceStructureParameters SourceCarrierShape SourceRawConstructorPayload
  SourceProjectionConstructor SourceTableVisible SourceTableEntries SourceModelExtension SourceFramedReading
  BlockHoleFacts CtorCheckFacts AcceptedMinorReadings UnitlikeIndexShape ConstructorDecoding IndexedCtor TupleTower
  GeneralConstructedFields SourceResolutionExtension SourceTableModel BlockProjectionScopes TemporarySyntaxScopes SourceDataInvariant
  MajorPreparation SpineModel FormerReplacementReading SourceEtaValues SourceEtaInvariant NullaryValueEta
  GeneralBlockEtaTargets GeneralStructurePayload GeneralBlockConstructorReading SourceEtaRows SourceTelescopeExtension
  SourceStructureReconstruction FittedParameterEquality CtorReturn SourceComparisonValues
  GeneralBlockRecursorConstruction SourceRecursorWitness SourcePrefixConditions BlockRecursor FlatTeleAcc TupleTower
  GeneralBlockPrefixReading GeneralBlockRecursorRuns GeneralBlockRuleSupport GeneralBlockCheckedRecursors
  SourceInstantiatedRuleContract SourceCertifiedInstalledRule ResolvedBlockValues GeneratedRecursorLevels FrozenBlockRecursor
  RecursiveMinor BlockPrefixPositions GeneratedSlotModel GeneratedSlotList SignatureReading BareRecursorModel SourceScopes
  SourcePositiveConstructorDecode AcceptedKDecoder KFieldShape.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralBlockCarrierFacts.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall OpenTyping FlatPositivityMono.
Local Opaque InductiveBlocks.levelIsProp.
Lemma combine_left:forall A B(xs:list A)(ys:list B),length xs=length ys->map fst(combine xs ys)=xs.
Proof.
  intros A B xs;induction xs;intros[|y ys]h;cbn[length]in h;try discriminate;[reflexivity|].
  cbn[combine map fst];f_equal;apply IHxs;lia.
Qed.
Section Eta.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)
  (rawp:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Variable result:GeneralBlockConstruction.Result C M H env old ops rawp q out.
Local Abbreviation ctx:=(GeneralBlockConstruction.context C M H env old ops rawp q out result).
Local Abbreviation holes:=(GeneralBlockConstruction.holes C M H env old ops rawp q out result).
Local Abbreviation outs:=(GeneralBlockConstruction.outputs C M H env old ops rawp q out result).
Local Abbreviation dss:=(GeneralBlockConstruction.data C M H env old ops rawp q out result).
Local Abbreviation indexRows:=(GeneralBlockConstruction.index_rows C M H env old ops rawp q out result).
Local Abbreviation first:=(GeneralBlockConstruction.first C M H env old ops rawp q out result).
Local Abbreviation final:=(GeneralBlockConstruction.final C M H env old ops rawp q out result).
Local Abbreviation cval:=(em_cval first).
Local Abbreviation env1:=(passEnv q).
Local Abbreviation p:=(passShape q).
Local Abbreviation cvs:=(passFormers q).
Local Abbreviation ctors:=(passCtors q).
Local Abbreviation sortss:=(passSorts q).
Local Abbreviation isRec:=(InductiveBlocks.blockRawRec rawp).
Local Abbreviation ids:=(fun m=>FormerCheckFacts.indices(ctxNumParams ctx)(nth m cvs InductiveBlocks.defaultCV)).
Local Abbreviation isorts:=(AcceptedIndexBounds.level ctx indexRows).
Local Abbreviation data:=(fun m=>nth m dss []).
Local Abbreviation base:=(fun _:nat=>P.empty C M).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation w phi:=(Level_eval phi(ctxSort ctx)).
Local Abbreviation u phi:=(fun m=>Level_eval phi(isorts m)).
Local Abbreviation pds:=(AcceptedMotiveRange.parameters cvs ctx).
Local Definition facts:=GeneralBlockConstruction.source C M H env old ops rawp q out result.
Local Definition block_run:=SourceFlatPassWitness.formers _ _ _ _ _ _ _ _ facts.
Local Definition context_run:=SourceFlatPassWitness.context _ _ _ _ _ _ _ _ facts.
Local Definition alignment:=SourceFlatPassWitness.alignment _ _ _ _ _ _ _ _ facts.
Local Definition groups_run:=SourceFlatPassWitness.groups _ _ _ _ _ _ _ _ facts.
Local Definition growth:=GeneralBlockConstruction.first_growth C M H env old ops rawp q out result.
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some rawp.
Hypothesis old_installed:SourceInstalledInvariant.Holds C M H env old.
Hypothesis resolution:SourceInstalledResolution.Holds env.
Hypothesis verified:verifiedChecks mode=true.
Hypothesis accepted:checkBlock ops env decl rawp=ret out.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Local Definition infer:=GeneralBlockConstruction.infer_first C M H env old ops rawp q out result.
Local Definition sort:=GeneralBlockConstruction.sort_first C M H env old ops rawp q out result.
Local Definition normal:=GeneralBlockConstruction.normal_first C M H env old ops rawp q out result.
Local Definition equal:=GeneralBlockConstruction.equal_first C M H env old ops rawp q out result.
Local Definition calls0 phi:=SourceInstalledInvariant.core C M H env old old_installed phi fuel mode verified.
Local Definition types0 phi cv hc rho:=SourceServices.checked_type env old(CoreKnot.pureKnot mode fuel)calls0 cv hc phi rho.
Local Definition types1 phi cv hc rho:=SourceDeclaration.closed_type_sound env1 first ops
  (fun ph=>infer ph 0)(fun ph=>sort ph 0)cv hc phi rho.
Lemma unique:NoDup(ctxNames ctx).
Proof. eapply GeneralBlockReadings.names_unique with(decl:=decl);eassumption. Qed.
Variable witness:GeneralBlockRecursorConstruction.Witness C M H env old ops rawp q out result decl.
Local Abbreviation env2:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)ctors env1).
Local Abbreviation middle:=(GeneralBlockConstruction.middle C M H env old ops rawp q out result).
Local Abbreviation g:=(GeneralBlockRecursorConstruction.generator C M H env old ops rawp q out result decl witness).
Local Abbreviation pre:=(GeneralBlockRecursorConstruction.prefix C M H env old ops rawp q out result decl witness).
Local Definition recfacts:=GeneralBlockRecursorConstruction.facts C M H env old ops rawp q out result decl witness.
Local Definition growth12:=GeneralBlockConstruction.middle_growth C M H env old ops rawp q out result.
Local Definition abs_run:=SourceFlatPassWitness.absolute _ _ _ _ _ _ _ _ facts.
Lemma gen_params:genParams g=ctxParams ctx.
Proof. exact(SourceRecursorWitness.parameters _ _ _ _ _ _ _ _ _ _ _ _ _ _ recfacts). Qed.
Lemma gen_np:genNumParams g=ctxNumParams ctx.
Proof.
  rewrite(SourceRecursorWitness.parameter_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ recfacts).
  exact(eq_sym(SourceFlatPassWitness.np _ _ _ _ _ _ _ _ facts)).
Qed.
Lemma prefix_run:prefixBinders g=Some pre.
Proof. exact(SourceRecursorWitness.prefix_run _ _ _ _ _ _ _ _ _ _ _ _ _ _ recfacts). Qed.
Lemma index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Proof. intros m cv hc;cbn beta;rewrite(nth_error_nth _ _ InductiveBlocks.defaultCV hc);reflexivity. Qed.
Local Definition defeq0 phi:=SourceServices.defeq env old(CoreKnot.pureKnot mode fuel)calls0 phi.
Local Definition ctor_runs:=GeneralBlockReadings.ctor_runs C M H env old mode fuel rawp q out result.
Local Definition levels:=GeneralBlockReadings.levels C M H env old mode fuel sourceNp decl rawp q out result shape.
Hypothesis pass:checkBlockPass ops env rawp isRec=ret q.
Hypothesis rhs_checked:GeneralBlockCheckedRecursors.Holds C M H env old ops rawp q out result decl witness.
Local Abbreviation entries:=(GeneralBlockRecursorConstruction.entries C M H env old ops rawp q out result decl witness).
Local Abbreviation gens:=(GeneralBlockRecursorConstruction.signatures C M H env old ops rawp q out result decl witness).
Local Abbreviation sss:=(GeneralBlockRecursorConstruction.slot_rows C M H env old ops rawp q out result decl witness).
Local Abbreviation slots:=(fun m j=>nth j(nth m sss[])[]).
Local Abbreviation env3:=(BlockRecursors.consBlockRecsT(Env_find env2)p 0 entries env2).
Local Abbreviation model3:=(GeneralBlockRecursorConstruction.recursor_model C M H env old ops rawp q out result decl witness).
Local Abbreviation envR:=(GeneratedRecursorCheck.classFeR p(genClasses g)gens(readClasses(passReading q))env2).
Local Definition recgrow:=GeneralBlockRecursorConstruction.recursor_growth C M H env old ops rawp q out result decl witness.
Local Definition assigned:=GeneralBlockRecursorConstruction.assigned C M H env old ops rawp q out result decl witness.
Local Definition check_members:=(combine(InductiveBlocks.bs_members p)cvs).
Lemma members_shape:map fst check_members=InductiveBlocks.bs_members p.
Proof.
  unfold check_members;apply combine_left.
  pose proof(f_equal (@length Name)(FormerLookupFacts.names _ _ _ _ _ _ _ _ _ block_run context_run))as hn.
  rewrite length_map in hn.
  pose proof(f_equal (@length Name)(proj1(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)))as he.
  unfold InductiveBlocks.memberNames in he;rewrite length_map in he;lia.
Qed.
Lemma checked:forall m,m<k->forall datum,In datum(data m)->FlatBlockAccessibility.DatumChecked ops env1 ctx datum.
Proof. intros m hm datum hd;exact(ConstructorBatchFacts.data_checked _ _ _ _ _ _ _ alignment m datum hd). Qed.
Lemma arity:forall m name,nth_error(ctxNames ctx)m=Some name->nestArity ctx name-length(ctxParams ctx)=length(ids m).
Proof. eapply GeneralBlockReadings.arity with(decl:=decl);eassumption. Qed.
Local Abbreviation params values:=(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base).
Local Abbreviation carrier phi values:=(FrozenBlockRecursor.carrier C M H cval env1 phi ctx(w phi)(u phi)ids data base values).
Local Abbreviation frame phi values:=(MemberHoleFrames.frame C M H cval env1 phi k(u phi)ids(params values)).
Local Abbreviation indices phi values:=(MemberHoleFrames.indices C M H cval env1 phi(u phi)ids(params values)).
Lemma annotated:forall phi values,
  HoleMonotonicity.SpineFit(em_cval middle)env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m,m<k->forall datum,In datum(data m)->SourceFramedReading.On env1 first phi
    (MemberHoleFrames.accRel C M H cval env1 phi(w phi)k(u phi)ids(params values))(hiAt ctx 0)(FlatBlockAccessibility.datumCrest datum).
Proof. intros phi;eapply GeneralBlockPrefixReading.annotated with(sourceNp:=sourceNp)(decl:=decl);eassumption. Qed.
Lemma sized:forall phi values,
  HoleMonotonicity.SpineFit(em_cval middle)env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m,m<k->forall datum,In datum(data m)->FlatTelescopeAccessibility.FieldsBoundOn C M H cval env1 phi(w phi)
    (MemberHoleFrames.accRel C M H cval env1 phi(w phi)k(u phi)ids(params values))
    (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(FlatBlockAccessibility.datumInputs datum)).
Proof. intros phi;eapply GeneralBlockPrefixReading.sized with(sourceNp:=sourceNp)(decl:=decl);eassumption. Qed.
Theorem presentation:forall phi values,
  HoleMonotonicity.SpineFit(em_cval middle)env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m is x,m<k->HoleMonotonicity.SpineFit cval env1 phi(params values)(ids m)is->
  x ∈ˢ P.app C M(carrier phi values m)(TupleTowers.tupW C M(u phi m)is)->
  exists j xs,ConstructorDecoding.Fit C M H cval env1 phi(u phi)(frame phi values)
    (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data)(carrier phi values)
    m(TupleTowers.tupW C M(u phi m)is)j xs /\x=IndexedConstructors.injection C M(w phi)j xs.
Proof.
  intros phi values hv m is x hm hi hx.
  eapply SourceCarrierShape.presentation with(ops:=ops)(model:=first).
  all:first[eassumption|exact(normal phi)|exact checked|exact(annotated phi values hv)|exact(sized phi values hv)|exact arity|
    exact(MemberHoleFrames.indices_fit C M H cval env1 phi(u phi)ids(params values)m is hi)].
Qed.
Theorem positive:forall phi values,
  HoleMonotonicity.SpineFit(em_cval middle)env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m is x,w phi<>0->m<k->HoleMonotonicity.SpineFit cval env1 phi(params values)(ids m)is->
  x ∈ˢ P.app C M(carrier phi values m)(TupleTowers.tupW C M(u phi m)is)->x<>P.empty C M /\x<>P.pt C M.
Proof.
  intros phi values hv m is x hw hm hi hx.
  eapply SourceCarrierShape.proper with(ops:=ops)(model:=first).
  all:first[eassumption|exact(normal phi)|exact checked|exact(annotated phi values hv)|exact(sized phi values hv)|exact arity|
    exact(MemberHoleFrames.indices_fit C M H cval env1 phi(u phi)ids(params values)m is hi)].
Qed.
Theorem decode_positive:forall phi values,
  HoleMonotonicity.SpineFit(em_cval middle)env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m is j xs,w phi<>0->m<k->HoleMonotonicity.SpineFit cval env1 phi(params values)(ids m)is->
  IndexedConstructors.injection C M(w phi)j xs ∈ˢ P.app C M(carrier phi values m)(TupleTowers.tupW C M(u phi m)is)->
  ConstructorDecoding.Fit C M H cval env1 phi(u phi)(frame phi values)
    (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data)(carrier phi values)
    m(TupleTowers.tupW C M(u phi m)is)j xs.
Proof.
  intros phi values hv m is j xs hw hm hi hx.
  eapply SourcePositiveConstructorDecode.fields_fit with(ops:=ops)(model:=first).
  all:first[eassumption|exact(normal phi)|exact checked|exact(annotated phi values hv)|exact(sized phi values hv)|exact arity|
    exact(MemberHoleFrames.indices_fit C M H cval env1 phi(u phi)ids(params values)m is hi)].
Qed.
Theorem decode_k:forall phi values,
  HoleMonotonicity.SpineFit(em_cval middle)env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  forall m is x,m<k->HoleMonotonicity.SpineFit cval env1 phi(params values)(ids m)is->
  caps_ruleK(InductiveBlocks.blockCapsAt p m isRec)=true->
  x ∈ˢ P.app C M(carrier phi values m)(TupleTowers.tupW C M(u phi m)is)->
  ConstructorDecoding.Fit C M H cval env1 phi(u phi)(frame phi values)
    (FlatBlockAccessibility.fields ctx data)(FlatBlockAccessibility.results ctx data)(carrier phi values)
    m(TupleTowers.tupW C M(u phi m)is)0[] /\x=IndexedConstructors.injection C M(w phi)0[].
Proof.
  intros phi values hv m is x hm hi hk hx.
  eapply AcceptedKDecoder.fields_fit with(ops:=ops)(model:=first)(env0:=env)(rawp:=rawp)(p:=p)(isRec:=isRec)
    (cvs:=cvs)(holes:=holes)(ctors:=ctors)(outs:=outs)(sorts:=sortss).
  all:first[eassumption|exact block_run|exact context_run|exact groups_run|exact alignment|
    exact(normal phi)|exact checked|exact(annotated phi values hv)|exact(sized phi values hv)|exact arity|
    exact(MemberHoleFrames.indices_fit C M H cval env1 phi(u phi)ids(params values)m is hi)].
Qed.
End Eta.
End GeneralBlockCarrierFacts.
Print Assumptions GeneralBlockCarrierFacts.presentation.
Print Assumptions GeneralBlockCarrierFacts.decode_k.
