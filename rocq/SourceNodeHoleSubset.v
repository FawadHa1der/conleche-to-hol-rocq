(** Admitted member and frame holes are below their true values when
    the visit hypotheses imply true carrier membership. Fitted and
    off-index branches are both retained, as in source dyn_holeRel. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockPositivity OpenTyping
  HoleMono SpineModel SourceFrame SourceOpenBindings GeneratedPrefixClosed StoredLfpDatum StoredFormerSyntax
  StoredFormerLevels StoredConstructorReading StoredContainerCoverage NestedPosDeriv SourcePosTree SourceNodeRuns
  SourceNodeList SourceNodeReadback SourceNodeValuation SourceNodeFrameTie SourceNodeAncestorFrame SourceNodeContextMotive
  SourceRootValuation SourceRootMemberLeaf SourceNodeOwners SourceNodeCoordinates SourceNodeOwnerFacts SourceNodeAdmissible SourceNodeHoleLeaf SourceNodeStackSuffix SourceNodeHoleArity SourceHoleFrameCases FlatPosMono NestedMonoMotive SourceStackBindings.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeHoleSubset.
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
Hypothesis valid:forall b m t y,G b m t y->SourceNodeAdmissible.trueElement C M H cval env ctx own blocks ns phi base xs b m t y.
Theorem member:forall owner prog sigma,Val owner G prog sigma->forall m,m<length(ctxNames ctx)->forall is,
  length is=nth m(ctxNumIndices ctx)0->forall y,
  P.mem C y(SpineModel.apps(sigma(hiAt ctx(length prog)-1-(ctxNumParams ctx+m)))is)->
  P.mem C y(SpineModel.apps(trueVal prog(hiAt ctx(length prog)-1-(ctxNumParams ctx+m)))is).
Proof.
  intros owner prog sigma accepted m bound is size y element.
  destruct accepted as[sat agree member_cases nested];destruct(member_cases m bound is size y element)as[good off].
  destruct(P.decide M(SourceNodeAdmissible.indexFit C M H cval env ctx own blocks ns phi base xs 0 m is))as[fit|outside];[|exact(off outside)].
  pose proof(valid 0 m _ y(good fit))as actual.
  unfold SourceNodeAdmissible.trueElement,SourceNodeAdmissible.point in actual.
  cbn[SourceNodeAdmissible.datum SourceNodeAdmissible.levels SourceNodeAdmissible.frame SourceNodeList.datum SourceNodeList.levels]in actual.
  unfold ST in *.
  rewrite(SourceRootMemberLeaf.reading C M H env model ctx own
    (StoredContainerCoverage.clauses C M H cval presentations own own_recorded)(syntax own own_recorded)(levels own own_recorded)
    names members common param_count bindings phi base xs prog m count stored_count own_fit bound is fit).
  exact actual.
Qed.
Theorem nested:forall owner prog sigma,SourceNodeReadback.ClosedStack prog->Val owner G prog sigma->forall i h,
  nth_error(rev prog)i=Some h->forall is,length is+length(keyArgs(holeKey h))=nestArity ctx(keyName(holeKey h))->forall y,
  P.mem C y(SpineModel.apps(sigma(hiAt ctx(length prog)-1-hiAt ctx i))is)->
  P.mem C y(SpineModel.apps(trueVal prog(hiAt ctx(length prog)-1-hiAt ctx i))is).
Proof.
  intros owner prog sigma closed accepted i h found is size y element.
  destruct accepted as[sat agree member_cases frameholes].
  destruct(frameholes i h found)as[pos[bound[member[suffix[key values]]]]].
  destruct(values is size y element)as[good off].
  set(o:=owner i)in *;set(t:=SourceNodeOwners.entry ns o).
  destruct(P.decide M(SourceNodeAdmissible.indexFit C M H cval env ctx own blocks ns phi base xs o
    (SourceNodeAdmissible.component env own blocks ns o(keyName(holeKey h)))is))as[fit|outside];[|exact(off outside)].
  pose proof(valid o _ _ y(good fit))as actual.
  assert(listed:In t ns)by(apply SourceNodeOwners.entry_in;assumption).
  pose proof(proj1(Forall_forall _ _)runs t listed)as run.
  destruct(SourceNodeStackSuffix.before NestHole prog(SourcePosTree.ancestor t)i h found suffix)as[before fullsuffix].
  unfold SourceNodeAdmissible.indexFit,SourceNodeAdmissible.trueElement,SourceNodeAdmissible.point,SourceNodeAdmissible.component,
    SourceNodeAdmissible.datum,SourceNodeAdmissible.levels in fit,actual.
  rewrite(SourceNodeAdmissible.frame_positive C M H cval env ctx ns phi base xs o pos),
    (SourceNodeCoordinates.datum V own blocks env ns o pos),(SourceNodeCoordinates.levels env ns phi o pos)in fit,actual.
  destruct(SourceNodeHoleLeaf.reading C M H TupleExt env model ctx own presentations cover syntax readings levels
    ops t phi base xs prog i h run count parameters closed found before fullsuffix member(frames t listed)(fits t listed))as[coordinate leaf].
  unfold ST in *;rewrite(leaf is fit);exact actual.
Qed.
Definition relation owner prog rho rho':=Val owner G prog rho /\rho'=trueVal prog.
Theorem checked:forall b,0<b->b<=length ns->RootOk ctx->forall owner,
  let prog:=SourcePosTree.ancestor(SourceNodeOwners.entry ns b)in
  FlatPositivityMono.HoleFrame ctx prog(hiAt ctx(length prog))(relation owner prog) /\
  NestedMonoMotive.Satisfied env model phi(SourceStackBindings.SourceStackBindings.vars ctx root prog)(relation owner prog).
Proof.
  intros b positive bound root_ok owner prog.
  assert(listed:In(SourceNodeOwners.entry ns b)ns)by(apply SourceNodeOwners.entry_in;assumption).
  destruct(contexts _ listed)as[closed satisfied].
  split.
  - apply(SourceHoleFrameCases.checked ctx prog(relation owner prog)root_ok).
    + intros i h found.
      destruct(SourceNodeOwners.found ops env ctx ns par runs parents(S b)b ltac:(lia)positive bound i h found)
        as[pos[limit[inside rest]]].
      apply(SourceNodeHoleArity.group C M H env ctx cval own presentations cover syntax readings ops
        (SourceNodeOwners.entry ns(SourceNodeOwners.ownerFuel ns par(S b)b i))).
      * apply(proj1(Forall_forall _ _)runs);apply SourceNodeOwners.entry_in;assumption.
      * exact inside.
    + intros rho rho'[accepted ->];destruct accepted as[sat agreement member_cases frame_cases];exact agreement.
    + intros m member_bound rho rho'[accepted ->]is size;exact(member owner prog rho accepted m member_bound is size).
    + intros i h found rho rho'[accepted ->]is size;exact(nested owner prog rho closed accepted i h found is size).
  - intros rho rho'[accepted ->];destruct accepted as[sat agreement member_cases frame_cases];exact(conj sat satisfied).
Qed.
End Top.
End SourceNodeHoleSubset.
Print Assumptions SourceNodeHoleSubset.member.
Print Assumptions SourceNodeHoleSubset.nested.
Print Assumptions SourceNodeHoleSubset.checked.
