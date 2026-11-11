(** Both source nested-container cases from the frame induction result.
    The chosen recorded group comes from the actual PosD frame. Parameter
    contexts are restricted to the executed key boundary, including the
    cached branch which returns to the root frame. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockInstall BlockPositivity OpenTyping HoleMono FlatPosMono SourceFrame SourceClaims
  SourceVariableBindings SourceOpenBindings SourceSpines SourceFramedReading ParameterContextBridge
  NestedPosDeriv NestedMonoMotive NestedAccMotive NestedFrameAccessibility NestedFieldAcc NestedContextPrefix NestedHoleRelation
  NestedRootRestriction NestedSubstitutionReading StoredLfpDatum StoredFormerSignature StoredFormerSyntax
  StoredConstructorReading StoredContainerCoverage StoredContainerGroup StoredGroupCoordinates StoredDerivedGroup
  StoredNestedArity SourceNestedContainerAccess LevelCompare NestedAccRestriction NestedComparableRelation NestedHolePositions HoleAcc FlatPosAcc.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNestedContainerAccCase.
Import BlockInstallation BlockPositivity OpenTyping.
Section Container.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(ops:CheckerOps)(ctx:NestCtx)(payload:nat).
Local Abbreviation cval:=(em_cval model).
Variable presentations:StoredContainerCoverage.Presentations C M H cval.
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H cval presentations).
Hypothesis cover:StoredContainerCoverage.Cover env ctx blocks.
Hypothesis signatures:forall datum,In datum blocks->StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:forall datum,In datum blocks->StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:forall datum,In datum blocks->StoredConstructorReading.Holds C M H datum env.
Hypothesis levels:forall datum,In datum blocks->forall m,m<StoredLfpDatum.members datum->forall cv caps,
  Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps)->forall psi,
  cval(StoredLfpDatum.member datum m)(Level_substFn psi(cv_lparams cv)(map LParam(cv_lparams cv)))=cval(StoredLfpDatum.member datum m)psi.
Hypothesis normal:forall d e nf,opWhnf ops env d e=ret nf->SourceClaims.Red env model phi d e nf.
Theorem branch:forall prog active d e w n us np ni checkedHi cty grp trees,
  active=prog\/active=[]->opWhnf ops env d e=ret w->getAppFn w=EConst n us->
  length(getAppArgs w)=np+ni->
  (forall x,In x(skipn np(getAppArgs w))->nestOcc(ctxNames ctx)(ctxNumParams ctx)(hiAt ctx(length prog))x=false)->
  (forall x,In x(firstn np(getAppArgs w))->SourceFrame.WScoped(hiAt ctx(length active))x)->
  nestInstType ctx checkedHi(mkNestKey n us(firstn np(getAppArgs w)))=ret(ni,cty)->
  In n(map fst grp)->NestedPositivity.PosD ops env ctx(NestedPositivity.frame active us(firstn np(getAppArgs w))grp)trees->
  NestedFrameAccessibility.Frame C M H env model phi ctx payload active us(firstn np(getAppArgs w))grp->
  NestedAccMotive.Field C M H env model phi ctx payload prog d e w.
Proof.
  intros prog active d e w n us np ni checkedHi cty grp trees reset run head count no_indices scope inst named deriv induction.
  apply(NestedFieldAcc.reduced C M H env model phi ops ctx payload normal prog d e w w run).
  intros vars size bound known q r depth holes typed satisfied free symmetric left;subst d.
  set(hi:=hiAt ctx(length active)).
  assert(prefix_bound:hi<=length vars).
  { unfold hi;destruct reset as[-> | ->];[exact depth|unfold hiAt in *;cbn[length];lia]. }
  set(ds:=firstn np(getAppArgs w)).
  set(ids:=skipn np(getAppArgs w)).
  assert(ds_count:length ds=np)by(unfold ds;rewrite length_firstn,count;lia).
  assert(ids_count:length ids=ni)by(unfold ids;rewrite length_skipn,count;lia).
  assert(shape:w=mkAppN(EConst n us)(ds++ids)).
  { unfold ds,ids;rewrite firstn_skipn,<-head;symmetry;apply mkAppN_getApp. }
  assert(arg_frames:Forall(SourceFrame.Frame(length vars))(ds++ids)).
  { pose proof(proj1 typed)as frame;rewrite shape in frame;exact(proj2(proj1(SourceSpines.frame _ _ _)frame)). }
  apply Forall_app in arg_frames as[ds_frames ids_frames].
  assert(ds_known:Forall(SourceVariableBindings.Known vars)ds).
  { apply Forall_forall;intros x inside;apply(SourceVariableBindings.known_sub vars w x);[|exact known].
    rewrite shape;apply SourceSpines.arg_sub;apply in_or_app;left;exact inside. }
  set(prefix:=firstn hi vars).
  assert(prefix_size:length prefix=hi)by(unfold prefix;rewrite length_firstn;apply Nat.min_l;exact prefix_bound).
  assert(prefix_frames:Forall(SourceFrame.Frame(length prefix))ds).
  { rewrite prefix_size;apply Forall_forall;intros x inside;apply(NestedContextPrefix.frame x(length vars)hi);
      [exact(proj1(Forall_forall _ _)ds_frames x inside)|exact(scope x inside)]. }
  assert(prefix_known:Forall(SourceVariableBindings.Known prefix)ds).
  { apply Forall_forall;intros x inside;apply NestedContextPrefix.known;
      [exact(proj1(Forall_forall _ _)ds_known x inside)|exact(scope x inside)]. }
  destruct(StoredDerivedGroup.derived C M H env ctx cval presentations cover ops active us ds grp trees deriv)
    as[datum[recorded group]].
  pose proof(StoredContainerCoverage.clauses C M H cval presentations datum recorded)as clause.
  pose proof(StoredContainerCoverage.block_metadata env ctx blocks cover datum recorded)as metadata.
  pose proof(StoredContainerCoverage.names_length C M H cval presentations datum recorded)as names.
  pose proof(StoredContainerCoverage.find_matches env ctx blocks cover)as lookup.
  destruct(StoredGroupCoordinates.member V datum n names
    ltac:(apply(StoredContainerGroup.complete _ _ _ _ _ _ group);exact named))as[member member_name].
  set(m:=StoredGroupCoordinates.index datum n)in *.
  destruct(induction datum clause(signatures datum recorded)(syntax datum recorded)(readings datum recorded)metadata group
    prefix prefix_size(NestedContextPrefix.bindings vars hi bound)prefix_frames prefix_known)
    as[lps[unique[arity[param_count[common[payload_level accessible]]]]]].
  destruct(common m member)as[cv[caps[found same_levels]]].
  set(psi:=UniverseCompare.substFn phi(cv_lparams cv)us).
  assert(index_count:length ids=length(StoredLfpDatum.indexFields datum m psi)).
  { rewrite ids_count;apply(StoredNestedArity.member C M H env ctx cval datum clause(syntax datum recorded)lookup
      m member cv caps us ds checkedHi ni cty found);[rewrite member_name;exact inst|symmetry;apply param_count]. }
  apply(SourceNestedContainerAccess.leaf C M H env model phi ctx datum clause(signatures datum recorded)m cv caps member found
    (levels datum recorded m member cv caps found)prog active(length vars)hi us ds ids w payload reset eq_refl prefix_bound depth
    ltac:(rewrite member_name;exact shape)ltac:(apply Forall_forall;exact scope)no_indices
    ltac:(symmetry;apply param_count)index_count ltac:(unfold psi;rewrite same_levels;exact payload_level)q r holes).
  - exact(SourceFramedReading.of_context env model phi(SourceVariableBindings.ContextOf vars)r(length vars)w typed satisfied).
  - exact symmetric.
  - assert(prefix_holes:FlatPositivityAcc.AccHoleFrame ctx active(length prefix)
      (NestedHolePositions.Q ctx active(length prefix))(NestedHoleRelation.drop(length vars-hi)r)).
    { rewrite prefix_size;exact(NestedAccRestriction.frame ctx prog active(length vars)q r reset depth holes). }
    assert(prefix_sat:NestedMonoMotive.Satisfied env model phi prefix(NestedHoleRelation.drop(length vars-hi)r)).
    { intros s s'[rho[rho'[rel[-> ->]]]];destruct(satisfied rho rho' rel)as[old old'];split;
        apply NestedContextPrefix.satisfied;assumption. }
    assert(prefix_free:payload<>0->HoleAccessibility.PtFreeOn C M H(NestedHolePositions.Q ctx active(length prefix))
      (NestedHoleRelation.drop(length vars-hi)r)).
    { intro positive;rewrite prefix_size;exact(NestedAccRestriction.point_free C M H ctx prog active(length vars)q r reset depth holes(free positive)). }
    pose proof(accessible _ prefix_holes prefix_sat prefix_free
      (NestedAccRestriction.symmetric _ r symmetric)(NestedAccRestriction.left _ r left))as support.
    rewrite prefix_size,<-same_levels in support;exact support.
Qed.
End Container.
End SourceNestedContainerAccCase.
Print Assumptions SourceNestedContainerAccCase.branch.
