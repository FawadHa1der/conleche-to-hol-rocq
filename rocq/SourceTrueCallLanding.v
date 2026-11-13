(** Every true-valued recursive leaf has fitted stored indices and
    belongs to its actual node carrier. Index membership is a conclusion,
    including root, ancestor and deeper-container cases. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceGeneratedHoleLanding SourceGeneratedContainerLanding SourceCallLeafTarget SourceDirectCallee SourceTargetClasses BlockRecursor BlockParts NestedRec Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockPositivity OpenTyping
  HoleMono SpineModel SourceFrame SourceOpenBindings GeneratedPrefixClosed StoredLfpDatum StoredFormerSyntax
  StoredFormerLevels StoredConstructorReading StoredContainerCoverage NestedPosDeriv SourcePosTree SourceNodeRuns
  SourceNodeList SourceNodeReadback SourceNodeValuation SourceNodeFrameTie SourceNodeAncestorFrame SourceNodeContextMotive
  SourceRootValuation SourceRootMemberHole SourceNodeOwners SourceNodeCoordinates SourceNodeOwnerFacts SourceNodeAdmissible SourceNodeHoleValue SourceNodeStackSuffix SourceNodeHoleIndexArity SourceHoleFrameCases FlatPosMono NestedMonoMotive SourceStackBindings StoredFormerSignature HoleSpineLanding StoredHoleLanding Tuple StoredGroupCoordinates SourceNodeLanding StoredIndexExtension TupleTower SourceNodeIndexLanding SourceCallLeafReading SourceFieldCallCore
  BlockInstall FlatTeleAcc RestoredTelescopeSyntax RestoredRecursivePath.
From ConLeche Require Import SourceTrueCallIndex SourceTrueContainerLanding.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTrueCallLanding.
Import BlockInstallation BlockPositivity BlockRecursors NestedPositivity OpenTyping FlatPositivityMono RestoredTelescopeSyntax.
Section Top.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Variables(env:Env)(model:EnvModel env)(ctx:NestCtx)(own:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Variable presentations:StoredContainerCoverage.Presentations C M H cval.
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H cval presentations).
Hypothesis cover:StoredContainerCoverage.Cover env ctx blocks.
Hypothesis signatures:forall datum,In datum blocks->StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:forall datum,In datum blocks->StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:forall datum,In datum blocks->StoredConstructorReading.Holds C M H datum env.
Hypothesis levels:forall datum,In datum blocks->StoredFormerLevels.Holds env cval datum.
Variables(ops:BlockInstall.BlockInstallation.CheckerOps)(ns:list PosTree)(par:nat->nat)(phi:Name->nat)(base:nat->V)(xs:list V)(root:list Expr).
Hypothesis own_recorded:In own blocks.
Hypothesis names:StoredLfpDatum.names own=ctxNames ctx.
Hypothesis members:length(ctxNames ctx)=StoredLfpDatum.members own.
Hypothesis common:forall m cv caps,m<StoredLfpDatum.members own->
  Env_find env(StoredLfpDatum.member own m)=Some(CIInd cv caps)->cv_lparams cv=ctxLps ctx.
Hypothesis param_count:length(ctxParams ctx)=ctxNumParams ctx.
Hypothesis bindings:SourceOpenBindings.Bound(ctxParams ctx).
Hypothesis count:ctxNumParams ctx<=length xs.
Hypothesis stored_count:length(StoredLfpDatum.params own phi)=ctxNumParams ctx.
Hypothesis own_fit:StoredLfpDatum.ParameterSat C M H own phi(SourceRootValuation.parameters ctx base xs).
Hypothesis parameters:Forall GeneratedPrefixClosed.Closed(ctxParams ctx).
Hypothesis runs:Forall(SourceNodeRuns.Runs ops env ctx)ns.
Hypothesis parents:SourceNodeOwners.ParentPtrs ns par.
Hypothesis frames:forall t,In t ns->Forall(SourceFrame.Frame(hiAt ctx(length(SourcePosTree.ancestor t))))(keyArgs(SourcePosTree.key t)).
Hypothesis fits:forall t,In t ns->StoredLfpDatum.ParameterSat C M H
  (SourceNodeList.selected own blocks env(keyName(SourcePosTree.key t)))
  (LevelCompare.UniverseCompare.substFn phi(SourceNodeList.levelParams env(keyName(SourcePosTree.key t)))(keyLevels(SourcePosTree.key t)))
  (SourceNodeList.nodeFrame C M H cval env ctx phi base xs t).
Local Abbreviation trueVal:=(SourceNodeValuation.trueVal C M H cval env phi ctx base xs).
Hypothesis contexts:forall t,In t ns->SourceNodeContextMotive.Node cval env phi ctx root trueVal t.
Local Abbreviation datum:=(SourceNodeAdmissible.datum env own blocks ns).
Local Abbreviation psi:=(SourceNodeAdmissible.levels env ns phi).
Local Abbreviation frame:=(SourceNodeAdmissible.frame C M H cval env ctx ns phi base xs).
Local Abbreviation Adm:=(SourceNodeAdmissible.Adm C M H cval env ctx own blocks ns phi base xs root).
Local Abbreviation Val:=(SourceNodeAdmissible.Val C M H cval env ctx own blocks ns phi base xs root).
Variables(p:InductiveBlocks.BlockShape)(out:list SourceTargetClasses.Row).
Definition component c b:=match b with 0=>InductiveBlocks.recTgtAt p c
  |_=>SourceNodeAdmissible.component env own blocks ns b(majorInd(SourceTargetClasses.major out c))end.
Lemma component_positive:forall c b,0<b->component c b=
  SourceNodeAdmissible.component env own blocks ns b(majorInd(SourceTargetClasses.major out c)).
Proof. intros c[|b]positive;[inversion positive|reflexivity]. Qed.
Theorem checked:forall caller c b owner prog leaf sub us pre i rp fvs fs ds,
  SourceCallLeafTarget.Cases ctx ns owner caller p out c prog leaf sub us pre b->
  SourceNodeReadback.ClosedStack prog->Val owner(fun _ _ _ _=>True)prog(trueVal prog)->
  i<=length fvs->i<=length fs->fvarRange leaf<=hiAt ctx(length prog)+i+length ds->
  (forall m,m<length(ctxNames ctx)->length(StoredLfpDatum.indexFields own m phi)=nth m(ctxNumIndices ctx)0)->
  let f:=imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs)in
  let vs:=RestoredRecursivePath.restoredVars f(hiAt ctx(length prog)+i)(rp+length fvs)ds in
  let image:=imagesAfter f(hiAt ctx(length prog)+i)vs in
  SourceFieldCallCore.Result C M H env model ctx phi base xs prog i rp fvs fs(trueVal prog)leaf(map fvarTypeD vs)->
  forall ys,HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList(xs++fs)base)
    (FlatTelescopeAccessibility.readFields(rp+length fvs)(map fvarTypeD vs))ys->
  let is:=SourceCallLeafReading.ruleValues C M H env model phi base xs rp fvs fs ys
    (skipn(majorNumParams(SourceTargetClasses.major out c))(pre++map(replaceFVars image)(getAppArgs leaf)))in
  SourceNodeAdmissible.indexFit C M H cval env ctx own blocks ns phi base xs b(component c b)is /\
  P.mem C(SourceNodeAdmissible.point C M env own blocks ns phi b(component c b)is)
    (StoredLfpDatum.indices C M H(datum b)(psi b)(frame b)(component c b)) /\
  P.mem C(SpineModel.apps(nth i fs(P.pt C M))ys)
    (P.app C M(StoredLfpDatum.carrier C M H(datum b)(psi b)(frame b)(component c b))
      (SourceNodeAdmissible.point C M env own blocks ns phi b(component c b)is)).
Proof.
  intros caller c b owner prog leaf sub us pre i rp fvs fs ds cases closed admitted before fieldBefore scope arities
    f vs image result ys fit is.
  destruct cases as[memberCase|[ancestorCase|containerCase]].
  - destruct memberCase as(zero & m & ty & bounded & head & arity & free & ownMember & target & np & params).
    subst b;cbn[component];rewrite target.
    unfold is;rewrite np.
    exact(SourceTrueCallIndex.member C M H env model ctx own phi base xs
      (StoredContainerCoverage.clauses C M H cval presentations own own_recorded)
      (signatures own own_recorded)(syntax own own_recorded)(levels own own_recorded)
      names members common param_count bindings count stored_count own_fit prog i rp fvs fs leaf ds m ty
      before fieldBefore scope bounded head ltac:(rewrite arities by exact bounded;exact arity)free result ys fit pre).
  - destruct ancestorCase as(owned & ty & h & ownerEq & selected & head & arity & free & named & outside & np & member & suffix).
    subst b.
    destruct(SourceNodeAdmissible.nested C M H cval env ctx own blocks ns phi base xs root owner(fun _ _ _ _=>True)prog(trueVal prog)admitted owned h selected)
      as[positive[bounded rest]].
    rewrite(component_positive c _ positive),named.
    unfold is;rewrite np.
    destruct(SourceNodeStackSuffix.before NestHole prog(SourcePosTree.ancestor(SourceNodeOwners.entry ns(owner owned)))owned h selected suffix)
      as[ancestorBefore ancestorSuffix].
    assert(listed:In(SourceNodeOwners.entry ns(owner owned))ns)by(apply SourceNodeOwners.entry_in;assumption).
    pose proof(SourceTrueCallIndex.ancestor C M H env model ctx own phi base xs presentations cover signatures syntax readings levels
      TupleExt ops(SourceNodeOwners.entry ns(owner owned))prog owned h
      (proj1(Forall_forall _ _)runs _ listed)count parameters closed selected ancestorBefore ancestorSuffix member(frames _ listed)(fits _ listed)
      i rp fvs fs leaf ds ty before fieldBefore scope head arity free result ys fit pre)as typed.
    unfold SourceNodeAdmissible.indexFit,SourceNodeAdmissible.point,SourceNodeAdmissible.component,SourceNodeAdmissible.datum,SourceNodeAdmissible.levels.
    rewrite(SourceNodeCoordinates.datum V own blocks env ns(owner owned)positive),
      (SourceNodeCoordinates.levels env ns phi(owner owned)positive),
      (SourceNodeAdmissible.frame_positive C M H cval env ctx ns phi base xs(owner owned)positive).
    exact typed.
  - destruct containerCase as(np & cs & ni & ty & positive & bounded & head & empty & external & found & enough & total & free & scopes & visited & occurrence & key & inst & outside & count' & deeper).
    assert(run:SourceNodeRuns.Runs ops env ctx(SourceNodeOwners.entry ns b)).
    { exact(proj1(Forall_forall _ _)runs _(SourceNodeOwners.entry_in ns b positive bounded)). }
    assert(scoped:Forall(Scoped(hiAt ctx(length prog)))(firstn np(getAppArgs leaf))).
    { apply Forall_forall;intros x member;destruct(scopes x member)as[closedArg range];split;assumption. }
    pose proof(SourceTrueContainerLanding.checked C M H env model ctx own presentations cover signatures syntax readings levels
      ns phi base xs TupleExt count ops b prog positive run occurrence i rp fvs fs leaf ds(majorInd(SourceTargetClasses.major out c))us np ni ty
      before fieldBefore scope head key enough total inst scoped free result ys fit)as typed.
    rewrite(component_positive c b positive);unfold is;rewrite empty,count';cbn[app].
    exact(proj2 typed).
Qed.
End Top.
End SourceTrueCallLanding.
Print Assumptions SourceTrueCallLanding.checked.
