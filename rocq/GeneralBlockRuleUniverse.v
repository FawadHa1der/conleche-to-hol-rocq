(** The actual plain-rule no-certificate branch has a positive frozen
    payload universe unless the selected rule is K. Zeroness metadata,
    declared-level support and level-name inclusion are all recovered from
    the accepted block and the exact retained recursor entry. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics LevelCompare
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail OpenTyping FlatPosMono HoleMono HoleFrame HoleAcc FlatTeleAcc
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
  GeneralEtaFabrication GeneralEtaPreparation SourceEtaFabrication CoreReduction SourceProjectionInvariant
  GeneralBlockRecursorConstruction GeneralBlockRecursorRuns SourceRecursorWitness SourceMajorEtaPreparation
  IotaExecution StoredRuleOrigins StoredEtaSignature CheckedRuleK AcceptedBlockMetadata ClassOwnMetadata.
From ConLeche Require Import KFieldShape GeneralBlockRuleSelection GeneralBlockRuntimeHead PlainNeverPropUniverse GeneratedRecursorLevels.
Import ListNotations.
Unset Implicit Arguments.
Module GeneralBlockRuleUniverse.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall OpenTyping FlatPositivityMono.
Local Opaque InductiveBlocks.levelIsProp.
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
Local Abbreviation env2:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)ctors env1).
Local Abbreviation middle:=(GeneralBlockConstruction.middle C M H env old ops rawp q out result).
Variable witness:GeneralBlockRecursorConstruction.Witness C M H env old ops rawp q out result decl.
Local Abbreviation entries:=(GeneralBlockRecursorConstruction.entries C M H env old ops rawp q out result decl witness).
Hypothesis pass:checkBlockPass ops env rawp isRec=ret q.
Lemma unique:NoDup(ctxNames ctx).
Proof. eapply GeneralBlockReadings.names_unique with(decl:=decl);eassumption. Qed.
Local Definition ctor_count:=GeneralBlockRecursorRuns.ctor_count C M H env old ops rawp q out result.
Lemma context_sort:ctxSort ctx=InductiveBlocks.bs_resSort p.
Proof.
  pose proof context_run as hx;unfold blockNestCtx in hx;apply bind_ok in hx as[c[hfirst hx]];
    apply bind_ok in hx as[[ps tail][hopen hx]];apply bind_ok in hx as[hs'[hholes hx]];inversion hx;reflexivity.
Qed.
Theorem positive:forall i rcv major rhss m,
  nth_error entries i=Some(rcv,(major,rhss))->majorMember major=Some m->m<k->
  forall next(model:EnvModel next),SourceModelExtension.Holds out(em_cval final)next(em_cval model)->
  forall theta rule ctor np nf us args rp,
  In rule(tgtStoredRules(Env_find env2)rcv(InductiveBlocks.rulePrefixAt p i)major rhss)->
  Env_find next(rr_ctor rule)=Some(CICtor ctor np nf)->length us=length(cv_lparams rcv)->rr_k rule=false->
  IotaExecution.iotaCase3 next rule ctor
    (fst(IotaExecution.recFireComparands rule(cv_lparams rcv)us(cv_lparams ctor)args rp))=false->
  Level_eval(Level_substFn theta(GeneratedRecursorLevels.params p)us)(ctxSort ctx)<>0.
Proof.
  intros i rcv major rhss m he hm hb next model extension theta rule ctor np nf us args rp hr hc hu hk hcase.
  destruct(GeneralBlockRuleSelection.source C M H env old mode fuel decl rawp q out result accepted witness pass
    i rcv major rhss m he hm hb rule hr)
    as(j&ctor'&nf'&rhs&recorded&datum&sorts&selected).
  destruct selected as(hj&hctor&hrow&hd&hdatum&hcheck&hlookup&hformer&hrhs&hname&hnf&hnp&hrhsEq&hplain&hK).
  assert(ext2:SourceModelExtension.Holds env2(em_cval middle)next(em_cval model)).
  { exact(SourceModelExtension.trans _ _ _ _ _ _(GeneralBlockConstruction.final_growth C M H env old ops rawp q out result)extension). }
  pose proof(SourceModelExtension.lookup _ _ _ _ ext2 _ _ hlookup)as hnext.
  rewrite <-hname,hc in hnext;inversion hnext;subst ctor' np nf'.
  pose proof(SourceModelExtension.lookup _ _ _ _
    (SourceModelExtension.grows _ _ _ _(GeneralBlockConstruction.middle_growth C M H env old ops rawp q out result))_ _ hformer)as hformer2.
  pose proof(SourceModelExtension.lookup _ _ _ _ ext2 _ _ hformer2)as hformerNext.
  assert(hall:In(ctor,rr_nfields rule)(concat ctors)).
  { apply in_concat;exists(nth m ctors[]);split;[apply nth_In;rewrite ctor_count;exact hb|exact(nth_error_In _ _ hrow)]. }
  assert(hctorL:cv_lparams ctor=ctxLps ctx).
  { eapply GeneralBlockReadings.levels with(sourceNp:=sourceNp)(decl:=decl);eassumption. }
  assert(hnameM:nth_error(ctxNames ctx)m=Some(nth m(ctxNames ctx)NAnon))by(apply nth_error_nth';exact hb).
  destruct(GeneralBlockReadings.metadata C M H env old mode fuel sourceNp decl rawp q out result shape accepted m _ hnameM)
    as[ci[hci hciLevels]].
  rewrite hformer in hci;inversion hci;subst ci;change(cv_lparams(nth m cvs InductiveBlocks.defaultCV)=ctxLps ctx)in hciLevels.
  assert(hsort:Level_allParamsDefined(cv_lparams(nth m cvs InductiveBlocks.defaultCV))(ctxSort ctx)=true).
  { rewrite hciLevels;eapply GeneralBlockReadings.sort_declared with(sourceNp:=sourceNp)(decl:=decl);eassumption. }
  pose proof(GeneralBlockRuntimeHead.levels C M H env old ops rawp q out result decl witness i rcv major rhss he)as hrec.
  assert(hnames:forall n,In n(cv_lparams(nth m cvs InductiveBlocks.defaultCV))->In n(cv_lparams rcv)).
  { intros n hin;rewrite hciLevels in hin;rewrite hrec.
    rewrite(proj1(proj2(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run)))in hin.
    unfold GeneratedRecursorLevels.params;destruct(InductiveBlocks.bs_large p);[right;exact hin|exact hin]. }
  assert(hcap:caps_sortZ(InductiveBlocks.blockCapsAt p m isRec)=InductiveBlocks.zeronessOf(ctxSort ctx)).
  { rewrite context_sort;unfold InductiveBlocks.blockCapsAt;
    destruct(InductiveBlocks.ms_ctors(nth m(InductiveBlocks.bs_members p)InductiveBlocks.defaultMember))as[|a[|b rest]];reflexivity. }
  rewrite <-hrec.
  eapply PlainNeverPropUniverse.positive with(T:=nth m(ctxNames ctx)NAnon)(levels:=map LParam(ctxLps ctx))
    (former:=nth m cvs InductiveBlocks.defaultCV)(caps:=InductiveBlocks.blockCapsAt p m isRec)
    (rule:=rule)(ctor:=ctor)(args:=args)(rp:=rp).
  all:first[eassumption|exact(CheckedRuleK.constructor_head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcheck)|rewrite hctorL,hciLevels;reflexivity].
Qed.
End Eta.
End GeneralBlockRuleUniverse.
Print Assumptions GeneralBlockRuleUniverse.positive.
