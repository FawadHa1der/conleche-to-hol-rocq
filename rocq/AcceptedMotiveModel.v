(** Every member's motive is selected from the actual accepted class run.
    Coverage, own-class metadata, member declaration lookup and motive slot
    existence are derived, leaving only original source services and the
    already-installed named assignments in the semantic interface. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics SpineModel
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck OpenTyping FlatPosMono
  HoleMono HoleFrame FlatTeleAcc FlatBlockAccess FlatRecursor TupleTower CurriedFormerInstall
  FormerCheckFacts ClassOwnMetadata ClassMajorFacts BlockHoleFacts BlockParameterValues
  BlockPrefixPositions BlockPrefixBindings PrefixRestoration PrefixParameterValues
  AcceptedFormerDomains InstalledFormerReading AcceptedPrefixParameters GrowingMotiveTyping GeneratedMajorReading
  ResolvedBlockValues DeclaredValueLevels EnvironmentGrowth SourceClaims
  GrowingStoredRecursorType FrozenBlockRecursor FlatRecursorValue CurriedIndexRecursor MotiveSlotFacts U4Slots
  AcceptedMotiveRange AcceptedRecursorStages ClassFieldBounds.
Import ListNotations.
Unset Implicit Arguments.
Module AcceptedMotiveModel.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck OpenTyping FlatPositivityMono.
Section Range.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env0 env1 env2:Env)(model0:EnvModel env0)(model1:EnvModel env1)(cval2:Name->(Name->nat)->V)
  (phi:Name->nat)(ops:CheckerOps)(rawp p:InductiveBlocks.BlockShape)(isRec:bool)(cvs:list ConstantVal)
  (ctx:NestCtx)(holes:list Expr)(ctors:list(list(ConstantVal*nat)))(g:ClassGen)(rd:ClassRead)(ms:list TargetMajor)
  (tys:list Expr)(pre:list Expr)(isorts:nat->Level)(ids:nat->list Expr)
  (data:nat->list FlatBlockAccessibility.CtorDatum)(base:nat->V).
Local Abbreviation cval0:=(em_cval model0).
Local Abbreviation cval1:=(em_cval model1).
Local Abbreviation k:=(length(ctxNames ctx)).
Local Abbreviation w psi:=(Level_eval psi(ctxSort ctx)).
Local Abbreviation u psi:=(fun q=>Level_eval psi(isorts q)).
Local Abbreviation parameters:=(AcceptedMotiveRange.parameters cvs ctx).
Hypothesis block_run:checkBlockInds ops env0 rawp isRec=ret(env1,(cvs,p)).
Hypothesis context_run:blockNestCtx p cvs(Env_find env1)=ret(ctx,holes).
Hypothesis growth01:EnvironmentGrowth.Grows env0 cval0 env1 cval1.
Hypothesis growth12:EnvironmentGrowth.Grows env1 cval1 env2 cval2.
Hypothesis defeq:forall dep a b,opDefEq ops env0 dep a b=ret true->SourceClaims.DefEq env0 model0 phi dep a b.
Hypothesis types:forall cv,checkConstantVal ops env0 cv=ret tt->forall rho,
  WellDenoted cval0 env0 phi rho(cv_type cv) /\ IsTy(interp cval0 env0 phi rho(cv_type cv)).
Hypothesis gen_classes:genClasses g=ms.
Hypothesis gen_params:genParams g=ctxParams ctx.
Hypothesis gen_np:genNumParams g=ctxNumParams ctx.
Hypothesis gen_slots:genSlots g=readSlots rd.
Hypothesis gen_types:genFormerTys g=tys.
Hypothesis former_types:resultMapM(classFormerTy env2 cvs)ms=ret tys.
Hypothesis prefix_run:prefixBinders g=Some pre.
Variables(initial:list TargetMajor)(table:list NestCtorNf).
Hypothesis classes_run:checkBlockClasses ops env1 p(ctxParams ctx)ctors=ret(rd,initial).
Hypothesis normals_run:classesNfs ops env2 p(map cv_type cvs)table initial=ret ms.
Hypothesis index_fields:forall m cv,nth_error cvs m=Some cv->ids m=FormerCheckFacts.indices(ctxNumParams ctx)cv.
Hypothesis resolved:forall m,m<k->ResolvedBlockValues.Support env0 ctx ids data(parameters m).
Hypothesis declared:forall m,m<k->DeclaredValueLevels.Support(ctxLps ctx)ctx ids data(parameters m).
Hypothesis sort_declared:Level_allParamsDefined(ctxLps ctx)(ctxSort ctx)=true.
Hypothesis indices_declared:forall q,q<k->Level_allParamsDefined(ctxLps ctx)(isorts q)=true.
Hypothesis metadata:forall m name,nth_error(ctxNames ctx)m=Some name->exists ci,
  Env_find env1 name=Some ci /\ cv_lparams(toConstantVal ci)=ctxLps ctx.
Hypothesis assignments:forall m name,nth_error(ctxNames ctx)m=Some name->forall psi,
  cval1 name psi=CurriedFormerInstallation.curried C M H cval0 env0 psi ctx(w psi)(u psi)ids data base(parameters m)m.
Lemma own:Forall(ClassOwnMetadata.Own p ctors(ctxParams ctx))ms.
Proof.
  apply(ClassOwnMetadata.classesNfs_own ops env2 p(map cv_type cvs)table initial ms ctors(ctxParams ctx));
    [exact(ClassOwnMetadata.checked_own _ _ _ _ _ _ _ classes_run)|exact normals_run].
Qed.
Lemma coverage:ClassMajorFacts.Coverage k ms.
Proof.
  assert(hk:k=InductiveBlocks.blockK p).
  { rewrite(proj1(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run));unfold InductiveBlocks.memberNames;rewrite length_map;reflexivity. }
  rewrite hk,(BlockPrefixPositions.coverage_member_map _ ms initial
    (ClassMajorFacts.classesNfs_memberMap _ _ _ _ _ _ _ normals_run)).
  exact(ClassMajorFacts.checked_coverage _ _ _ _ _ _ _ classes_run).
Qed.
Lemma former_at:forall m,m<k->exists cv,nth_error cvs m=Some cv.
Proof.
  intros m hm;assert(hlen:length cvs=k).
  { destruct(FormerCheckFacts.checkBlockInds_items _ _ _ _ _ _ _ block_run)as[hn[he rest]].
    pose proof(f_equal(@length Name)hn)as hl;rewrite length_map in hl.
    rewrite(proj1(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context_run));unfold InductiveBlocks.memberNames in *;rewrite he;exact hl. }
  exists(nth m cvs InductiveBlocks.defaultCV);apply nth_error_nth';lia.
Qed.
Theorem range:forall values,
  HoleMonotonicity.SpineFit cval2 env2 phi base(FlatTelescopeAccessibility.readFields 0 pre)values->
  (forall m,m<k->u phi m=0->TupleTowers.PropS C M(TupleTowers.teleOfFields C M H cval1 env1 phi
    (HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)(ids m)))->forall m i x,m<k->
  i ∈ˢ MemberHoleFrames.indices C M H cval1 env1 phi(u phi)ids(HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)m->
  x ∈ˢ P.app C M(CurriedFormerInstallation.carrierAt C M H cval1 env1 phi ctx(w phi)(u phi)ids data
    (HoleMonotonicity.consList(firstn(ctxNumParams ctx)values)base)m)i->
  FlatRecursor.motive C M H ids(BlockPrefixBindings.motives(P.pt C M)g values)m i x ∈ˢ typeU(Level_eval phi(genElim g)).
Proof.
  intros values hv hprop m i x hm hi hx;destruct(former_at m hm)as[cv hcv].
  destruct(AcceptedRecursorStages.member_motive _ _ _ _ _ _ _ _ _ _ _ _ classes_run normals_run coverage m hm)as[c[s[hc hs]]].
  exact(AcceptedMotiveRange.computed_range C M H env0 env1 env2 model0 model1 cval2 phi ops rawp p isRec cvs ctx holes ctors
    g rd ms tys pre isorts ids data base block_run context_run growth01 growth12 defeq types gen_classes gen_params gen_np gen_slots
    gen_types former_types prefix_run coverage own index_fields resolved declared sort_declared indices_declared metadata assignments
    c m cv s hc hm hcv hs values hv(hprop m hm)i x hi hx).
Qed.
Theorem signature:forall c m ty,majorMember(nth c ms defaultMajor)=Some m->m<k->
  classGenRecTy g c=Some ty->genPrefix g=pre->ConstructorU4Slots.FieldsScoped 0 pre->
  interp cval2 env2 phi base ty=FrozenBlockRecursor.type C M H cval1 cval2 env1 env2 phi ctx(w phi)(u phi)ids data base
    (FlatTelescopeAccessibility.readFields 0 pre)(BlockPrefixPositions.motivePos g)m.
Proof.
  intros c m ty hc hm ht hp hsc;destruct(former_at m hm)as[cv hcv].
  assert(hc':c<length ms).
  { destruct(Nat.lt_ge_cases c(length ms));[assumption|rewrite nth_overflow in hc by assumption;discriminate]. }
  destruct(ClassFieldBounds.checked_bounds _ _ _ _ _ _ _ classes_run)as[hlen rest].
  rewrite(ClassFieldBounds.classesNfs_length _ _ _ _ _ _ _ normals_run),hlen in hc'.
  destruct(MotiveSlotFacts.motiveSlot_exists rd c hc')as[s hs].
  exact(AcceptedMotiveRange.signature C M H env0 env1 env2 model0 model1 cval2 phi ops rawp p isRec cvs ctx holes ctors
    g rd ms tys pre isorts ids data base block_run context_run growth01 growth12 defeq types gen_classes gen_params gen_np gen_slots
    gen_types former_types prefix_run coverage own index_fields resolved declared sort_declared indices_declared metadata assignments
    c m cv s ty hc hm hcv hs ht hp hsc).
Qed.
End Range.
End AcceptedMotiveModel.
Print Assumptions AcceptedMotiveModel.range.
Print Assumptions AcceptedMotiveModel.signature.
