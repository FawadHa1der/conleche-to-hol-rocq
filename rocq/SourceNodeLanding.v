(** Actual admissible member and frame calls land in their owner carriers.
    Off-index fallback is eliminated by full carrier-hole equality. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockPositivity OpenTyping
  HoleMono SpineModel SourceFrame SourceOpenBindings GeneratedPrefixClosed StoredLfpDatum StoredFormerSyntax
  StoredFormerLevels StoredConstructorReading StoredContainerCoverage NestedPosDeriv SourcePosTree SourceNodeRuns
  SourceNodeList SourceNodeReadback SourceNodeValuation SourceNodeFrameTie SourceNodeAncestorFrame SourceNodeContextMotive
  SourceRootValuation SourceRootMemberHole SourceNodeOwners SourceNodeCoordinates SourceNodeOwnerFacts SourceNodeAdmissible SourceNodeHoleValue SourceNodeStackSuffix SourceNodeHoleIndexArity SourceHoleFrameCases FlatPosMono NestedMonoMotive SourceStackBindings StoredFormerSignature HoleSpineLanding StoredHoleLanding Tuple StoredGroupCoordinates.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeLanding.
Import BlockPositivity NestedPositivity OpenTyping.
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
Variable G:nat->nat->V->V->Prop.
Theorem member:forall owner prog sigma,Val owner G prog sigma->forall m,m<length(ctxNames ctx)->forall is,
  length is=nth m(ctxNumIndices ctx)0->length(StoredLfpDatum.indexFields own m phi)=nth m(ctxNumIndices ctx)0->
  HoleSpineLanding.Extends C M H(StoredLfpDatum.frozenValues own)(StoredLfpDatum.frozenEnv own)phi(frame 0)(StoredLfpDatum.indexFields own m phi)is->forall y,
  P.mem C y(SpineModel.apps(sigma(hiAt ctx(length prog)-1-(ctxNumParams ctx+m)))is)->
  SourceNodeAdmissible.indexFit C M H cval env ctx own blocks ns phi base xs 0 m is /\
  G 0 m(SourceNodeAdmissible.point C M env own blocks ns phi 0 m is)y.
Proof.
  intros owner prog sigma accepted m bound is size index_count extends y element.
  destruct accepted as[sat agree member_cases nested];destruct(member_cases m bound is size y element)as[good off].
  destruct(P.decide M(SourceNodeAdmissible.indexFit C M H cval env ctx own blocks ns phi base xs 0 m is))as[fit|outside].
  - exact(conj fit(good fit)).
  - exfalso;apply outside;pose proof(off outside)as actual.
    pose proof(SourceRootMemberHole.reading C M H env model ctx own
      (StoredContainerCoverage.clauses C M H cval presentations own own_recorded)(signatures own own_recorded)(syntax own own_recorded)(levels own own_recorded)
      names members common param_count bindings phi base xs prog m count stored_count own_fit bound)as reading.
    pose proof(f_equal(fun f=>SpineModel.apps f is)reading)as applied.
    assert(width:m<StoredLfpDatum.width own).
    { rewrite members in bound;exact(Nat.lt_le_trans _ _ _ bound(StoredLfpDatum.members_first C M H own cval
        (StoredContainerCoverage.clauses C M H cval presentations own own_recorded))). }
    exact(proj1(StoredHoleLanding.extended C M H own phi(frame 0)(StoredLfpDatum.carrier C M H own phi(frame 0))m is
      width(Tuples.lfpTuple_mem C M H _ _ _ _)ltac:(lia)extends y(eq_rect _ (P.mem C y)actual _ applied))).
Qed.
Theorem nested:forall owner prog sigma,SourceNodeReadback.ClosedStack prog->Val owner G prog sigma->forall i h,
  nth_error(rev prog)i=Some h->forall is,length is+length(keyArgs(holeKey h))=nestArity ctx(keyName(holeKey h))->
  HoleSpineLanding.Extends C M H(StoredLfpDatum.frozenValues(datum(owner i)))(StoredLfpDatum.frozenEnv(datum(owner i)))
    (psi(owner i))(frame(owner i))(StoredLfpDatum.indexFields(datum(owner i))
      (SourceNodeAdmissible.component env own blocks ns(owner i)(keyName(holeKey h)))(psi(owner i)))is->forall y,
  P.mem C y(SpineModel.apps(sigma(hiAt ctx(length prog)-1-hiAt ctx i))is)->
  SourceNodeAdmissible.indexFit C M H cval env ctx own blocks ns phi base xs(owner i)
    (SourceNodeAdmissible.component env own blocks ns(owner i)(keyName(holeKey h)))is /\
  G(owner i)(SourceNodeAdmissible.component env own blocks ns(owner i)(keyName(holeKey h)))
    (SourceNodeAdmissible.point C M env own blocks ns phi(owner i)(SourceNodeAdmissible.component env own blocks ns(owner i)(keyName(holeKey h)))is)y.
Proof.
  intros owner prog sigma closed accepted i h found is size extends y element.
  destruct accepted as[sat agree member_cases frameholes].
  destruct(frameholes i h found)as[pos[bound[member[suffix[key values]]]]].
  destruct(values is size y element)as[good off].
  set(o:=owner i)in *;set(t:=SourceNodeOwners.entry ns o).
  destruct(P.decide M(SourceNodeAdmissible.indexFit C M H cval env ctx own blocks ns phi base xs o
    (SourceNodeAdmissible.component env own blocks ns o(keyName(holeKey h)))is))as[fit|outside].
  - exact(conj fit(good fit)).
  - exfalso;apply outside;pose proof(off outside)as actual.
    assert(listed:In t ns)by(apply SourceNodeOwners.entry_in;assumption).
    pose proof(proj1(Forall_forall _ _)runs t listed)as run.
    destruct(SourceNodeStackSuffix.before NestHole prog(SourcePosTree.ancestor t)i h found suffix)as[before fullsuffix].
    unfold SourceNodeAdmissible.indexFit,SourceNodeAdmissible.component,SourceNodeAdmissible.datum,SourceNodeAdmissible.levels in extends|-*.
    rewrite(SourceNodeAdmissible.frame_positive C M H cval env ctx ns phi base xs o pos),
      (SourceNodeCoordinates.datum V own blocks env ns o pos),(SourceNodeCoordinates.levels env ns phi o pos)in extends|-*.
    destruct(SourceNodeHoleValue.reading C M H TupleExt env model ctx own presentations cover signatures syntax readings levels
      ops t phi base xs prog i h run count parameters closed found before fullsuffix member(frames t listed)(fits t listed))as[coordinate reading].
    pose proof(SourceNodeHoleIndexArity.group C M H env ctx cval own presentations cover syntax readings ops t run h member(psi o))as arity.
    set(d:=SourceNodeList.selected own blocks env(keyName(SourcePosTree.key t)))in *.
    set(u:=LevelCompare.UniverseCompare.substFn phi(SourceNodeList.levelParams env(keyName(SourcePosTree.key t)))(keyLevels(SourcePosTree.key t)))in *.
    assert(same:psi o=u)by(apply SourceNodeCoordinates.levels;exact pos).
    rewrite same in arity.
    assert(width:StoredGroupCoordinates.index d(keyName(holeKey h))<StoredLfpDatum.width d).
    { apply(Nat.lt_le_trans _ _ _ coordinate);apply(StoredLfpDatum.members_first C M H d cval).
      apply(StoredContainerCoverage.clauses C M H cval presentations).
      change(In(SourceNodeList.selected own blocks env(keyName(SourcePosTree.key t)))blocks);apply SourceNodeList.selected_recorded;exact own_recorded. }
    pose proof(f_equal(fun f=>SpineModel.apps f is)reading)as applied.
    exact(proj1(StoredHoleLanding.extended C M H d u(SourceNodeList.nodeFrame C M H cval env ctx phi base xs t)
      (StoredLfpDatum.carrier C M H d u(SourceNodeList.nodeFrame C M H cval env ctx phi base xs t))_ is width
      (Tuples.lfpTuple_mem C M H _ _ _ _)ltac:(lia)extends y(eq_rect _ (P.mem C y)actual _ applied))).
Qed.
End Top.
End SourceNodeLanding.
Print Assumptions SourceNodeLanding.member.
Print Assumptions SourceNodeLanding.nested.
