(** All three fixed generated leaf targets land under each admitted
    candidate: in its own tuple, an ancestor predicate, or an admitted
    deeper container. Actual restored domains and stored indices exclude
    the off-index alternatives. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceGeneratedHoleLanding SourceGeneratedContainerLanding SourceCallLeafTarget SourceDirectCallee SourceTargetClasses BlockRecursor BlockParts NestedRec Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockPositivity OpenTyping
  HoleMono SpineModel SourceFrame SourceOpenBindings GeneratedPrefixClosed StoredLfpDatum StoredFormerSyntax
  StoredFormerLevels StoredConstructorReading StoredContainerCoverage NestedPosDeriv SourcePosTree SourceNodeRuns
  SourceNodeList SourceNodeReadback SourceNodeValuation SourceNodeFrameTie SourceNodeAncestorFrame SourceNodeContextMotive
  SourceRootValuation SourceRootMemberHole SourceNodeOwners SourceNodeCoordinates SourceNodeOwnerFacts SourceNodeAdmissible SourceNodeHoleValue SourceNodeStackSuffix SourceNodeHoleIndexArity SourceHoleFrameCases FlatPosMono NestedMonoMotive SourceStackBindings StoredFormerSignature HoleSpineLanding StoredHoleLanding Tuple StoredGroupCoordinates SourceNodeLanding StoredIndexExtension TupleTower SourceNodeIndexLanding SourceCallLeafReading SourceFieldCallCore
  BlockInstall FlatTeleAcc RestoredTelescopeSyntax RestoredRecursivePath.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCallCandidateLanding.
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
Definition Landing caller c b is y G Y:Prop:=
  let idx:=SourceNodeAdmissible.point C M env own blocks ns phi b(component c b)is in
  (b=caller /\P.mem C y(P.app C M(Y(component c b))idx)) \/G b(component c b)idx y \/
  (SourcePosTree.depth ns caller<SourcePosTree.depth ns b /\b<S(length ns) /\exists rho,
    Adm par b(NestedRecursion.addOwn C M G caller(StoredLfpDatum.width(datum caller))
      (StoredLfpDatum.indices C M H(datum caller)(psi caller)(frame caller))Y)rho /\
    P.mem C y(P.app C M(StoredLfpDatum.carrier C M H(datum b)(psi b)rho(component c b))idx)).
Theorem added:forall caller c b is y G Y,
  NestedRecursion.addOwn C M G caller(StoredLfpDatum.width(datum caller))
    (StoredLfpDatum.indices C M H(datum caller)(psi caller)(frame caller))Y
    b(component c b)(SourceNodeAdmissible.point C M env own blocks ns phi b(component c b)is)y->
  Landing caller c b is y G Y.
Proof.
  intros caller c b is y G Y added;destruct added as[outer|[equal[bounded[inside element]]]].
  - right;left;exact outer.
  - left;exact(conj equal element).
Qed.
Theorem checked:forall caller c b owner G Y prog sigma leaf sub us pre i rp fvs fs ds,
  SourceCallLeafTarget.Cases ctx ns owner caller p out c prog leaf sub us pre b->
  (forall n lv,getAppFn leaf=EConst n lv->SourceDirectCallee.Owners ns par b owner prog)->
  SourceNodeReadback.ClosedStack prog->
  let bigger:=NestedRecursion.addOwn C M G caller(StoredLfpDatum.width(datum caller))
    (StoredLfpDatum.indices C M H(datum caller)(psi caller)(frame caller))Y in
  Val owner bigger prog sigma->i<=length fvs->i<=length fs->
  fvarRange leaf<=hiAt ctx(length prog)+i+length ds->
  (forall m,m<length(ctxNames ctx)->length(StoredLfpDatum.indexFields own m phi)=nth m(ctxNumIndices ctx)0)->
  component c b<StoredLfpDatum.width(datum b)->
  let f:=imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs)in
  let vs:=RestoredRecursivePath.restoredVars f(hiAt ctx(length prog)+i)(rp+length fvs)ds in
  let image:=imagesAfter f(hiAt ctx(length prog)+i)vs in
  SourceFieldCallCore.Result C M H env model ctx phi base xs prog i rp fvs fs sigma leaf(map fvarTypeD vs)->
  forall ys,HoleMonotonicity.SpineFit cval env phi(HoleMonotonicity.consList(xs++fs)base)
    (FlatTelescopeAccessibility.readFields(rp+length fvs)(map fvarTypeD vs))ys->
  let is:=SourceCallLeafReading.ruleValues C M H env model phi base xs rp fvs fs ys
    (skipn(majorNumParams(SourceTargetClasses.major out c))(pre++map(replaceFVars image)(getAppArgs leaf)))in
  P.mem C(SourceNodeAdmissible.point C M env own blocks ns phi b(component c b)is)
    (StoredLfpDatum.indices C M H(datum b)(psi b)(frame b)(component c b))->
  Landing caller c b is(SpineModel.apps(nth i fs(P.pt C M))ys)G Y.
Proof.
  intros caller c b owner G Y prog sigma leaf sub us pre i rp fvs fs ds cases owners closed bigger admitted
    before fieldBefore scope arities width f vs image result ys fit is inside.
  destruct cases as[memberCase|[ancestorCase|containerCase]].
  - destruct memberCase as (zero & m & ty & bounded & head & arity & free & ownMember & target & np & params).
    subst b;cbn[component]in width,inside;rewrite target in width,inside.
    assert(indices:is=SourceCallLeafReading.ruleValues C M H env model phi base xs rp fvs fs ys
      (skipn(length pre)(pre++map(replaceFVars image)(getAppArgs leaf))))by(unfold is;rewrite np;reflexivity).
    rewrite indices in inside|-*.
    assert(landed:SourceNodeAdmissible.indexFit C M H cval env ctx own blocks ns phi base xs 0 m
      (SourceCallLeafReading.ruleValues C M H env model phi base xs rp fvs fs ys
        (skipn(length pre)(pre++map(replaceFVars image)(getAppArgs leaf)))) /\
      bigger 0 m(SourceNodeAdmissible.point C M env own blocks ns phi 0 m
        (SourceCallLeafReading.ruleValues C M H env model phi base xs rp fvs fs ys
          (skipn(length pre)(pre++map(replaceFVars image)(getAppArgs leaf)))))(SpineModel.apps(nth i fs(P.pt C M))ys)).
    { eapply SourceGeneratedHoleLanding.member;try eassumption;apply arities;exact bounded. }
    apply added;cbn[component];rewrite target;exact(proj2 landed).
  - destruct ancestorCase as (owned & ty & h & ownerEq & selected & head & arity & free & named & outside & np & member & suffix).
    subst b.
    destruct(SourceNodeAdmissible.nested C M H cval env ctx own blocks ns phi base xs root owner bigger prog sigma admitted owned h selected)
      as[positive[bounded rest]].
    rewrite(component_positive c _ positive),named in width,inside.
    assert(indices:is=SourceCallLeafReading.ruleValues C M H env model phi base xs rp fvs fs ys
      (skipn(length pre)(pre++map(replaceFVars image)(getAppArgs leaf))))by(unfold is;rewrite np;reflexivity).
    rewrite indices in inside|-*.
    assert(landed:SourceNodeAdmissible.indexFit C M H cval env ctx own blocks ns phi base xs(owner owned)
      (SourceNodeAdmissible.component env own blocks ns(owner owned)(keyName(holeKey h)))
      (SourceCallLeafReading.ruleValues C M H env model phi base xs rp fvs fs ys
        (skipn(length pre)(pre++map(replaceFVars image)(getAppArgs leaf)))) /\
      bigger(owner owned)(SourceNodeAdmissible.component env own blocks ns(owner owned)(keyName(holeKey h)))
        (SourceNodeAdmissible.point C M env own blocks ns phi(owner owned)
          (SourceNodeAdmissible.component env own blocks ns(owner owned)(keyName(holeKey h)))
          (SourceCallLeafReading.ruleValues C M H env model phi base xs rp fvs fs ys
            (skipn(length pre)(pre++map(replaceFVars image)(getAppArgs leaf)))))(SpineModel.apps(nth i fs(P.pt C M))ys)).
    { eapply SourceGeneratedHoleLanding.nested;try eassumption. }
    apply added;rewrite(component_positive c _ positive),named;exact(proj2 landed).
  - destruct containerCase as (np & cs & ni & ty & positive & bounded & head & empty & external & found & enough & total & free & scopes & visited & occurrence & key & inst & outside & count' & deeper).
    rewrite(component_positive c b positive)in width,inside.
    assert(run:SourceNodeRuns.Runs ops env ctx(SourceNodeOwners.entry ns b)).
    { exact(proj1(Forall_forall _ _)runs _(SourceNodeOwners.entry_in ns b positive bounded)). }
    assert(scoped:Forall(Scoped(hiAt ctx(length prog)))(firstn np(getAppArgs leaf))).
    { apply Forall_forall;intros x member;destruct(scopes x member)as[closedArg range];split;assumption. }
    destruct(SourceGeneratedContainerLanding.checked C M H env model ctx own presentations cover signatures syntax readings levels
      ns phi base xs root ops par b owner bigger prog sigma positive run occurrence admitted
      (owners _ _ head)i rp fvs fs leaf ds(majorInd(SourceTargetClasses.major out c))us np ni ty
      before fieldBefore scope head key enough total inst scoped free result ys fit)
      as[rho[accepted[parameterSat[indexFit[indexMember element]]]]].
    right;right;split;[exact deeper|split;[lia|exists rho;split;[exact accepted|]]].
    rewrite(component_positive c b positive);unfold is;rewrite empty,count';cbn[app];exact element.
Qed.
End Top.
End SourceCallCandidateLanding.
Print Assumptions SourceCallCandidateLanding.checked.
