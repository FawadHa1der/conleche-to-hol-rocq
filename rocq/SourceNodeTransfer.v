(** Full source dyn_trans: every constructor fit under node admission
    transfers to the true carrier. Root transfer uses derived stored-fit
    accessibility; nested transfer uses actual executed positivity rows,
    computed hole ownership and full admitted-to-true hole comparison. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics BlockPositivity OpenTyping
  HoleMono SpineModel SourceFrame SourceOpenBindings GeneratedPrefixClosed StoredLfpDatum StoredFormerSyntax
  StoredFormerLevels StoredConstructorReading StoredContainerCoverage NestedPosDeriv SourcePosTree SourceNodeRuns
  SourceNodeList SourceNodeReadback SourceNodeValuation SourceNodeFrameTie SourceNodeAncestorFrame SourceNodeContextMotive
  SourceRootValuation SourceRootMemberLeaf SourceNodeOwners SourceNodeCoordinates SourceNodeOwnerFacts SourceNodeAdmissible SourceNodeHoleLeaf SourceNodeStackSuffix SourceNodeHoleArity SourceHoleFrameCases FlatPosMono NestedMonoMotive SourceStackBindings SourceNodeHoleSubset SourceSignedNodeTransfer SourceSignedContext StoredPresentationVisibility SourceNodeBindingMotive SourceClaims BlockInstall CoreReduction CoreKnot StoredLfpAccess Access Tuple.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeTransfer.
Import BlockInstallation BlockPositivity NestedPositivity OpenTyping CoreReduction CoreKnot.
Section Transfer.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Variables(env:Env)(model:EnvModel env)(ctx:NestCtx)(own:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Variable foundation:SourceSignedContext.Holds C M H env cval ctx.
Let presentations:=StoredPresentationVisibility.presentations C M H env cval(SourceSignedContext.recorded C M H env cval ctx foundation).
Let blocks:=StoredContainerCoverage.blocks C M H cval presentations.
Let cover:=SourceSignedContext.coverage C M H env cval ctx foundation.
Let syntax:=SourceSignedContext.syntax C M H env cval ctx foundation.
Let readings:=SourceSignedContext.readings C M H env cval ctx foundation.
Let levels:=SourceSignedContext.levels C M H env cval ctx foundation.
Variables(mode:CheckMode)(fuel:nat)(ns:list PosTree)(par:nat->nat)(phi:Name->nat)(base:nat->V)(xs:list V)(root:list Expr).
Let ops:=opsAt mode fuel.
Hypothesis root_ok:RootOk ctx.
Hypothesis depth:length root=hiAt ctx 0.
Hypothesis infer_calls:forall f d e ty,infer(pureKnot mode f)env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis defeq_calls:forall f d a b,defeq(pureKnot mode f)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis eager_calls:forall f d a b,defeqE(pureKnot mode f)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis sort:forall f d ty u,opEnsureSort(opsAt mode f)env d ty=ret u->SourceClaims.Red env model phi d ty(ESort u).
Hypothesis normal:forall f d e nf,opWhnf(opsAt mode f)env d e=ret nf->SourceClaims.Red env model phi d e nf.
Hypothesis node_bindings:forall t,In t ns->SourceNodeBindingMotive.Node ctx root t.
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
Theorem checked:forall b,b<S(length ns)->forall rho,Adm par b G rho->forall Y,
  Tuples.InTupleSpace C M(StoredLfpDatum.level(datum b)(psi b))(StoredLfpDatum.width(datum b))
    (StoredLfpDatum.indices C M H(datum b)(psi b)(frame b))Y->
  Tuples.TupleLe C M(StoredLfpDatum.width(datum b))(StoredLfpDatum.indices C M H(datum b)(psi b)(frame b))Y
    (StoredLfpDatum.carrier C M H(datum b)(psi b)(frame b))->
  forall idx c j fs,c<StoredLfpDatum.width(datum b)->StoredLfpDatum.Fits C M H(datum b)(psi b)rho Y idx c j fs->
    StoredLfpDatum.Fits C M H(datum b)(psi b)(frame b)(StoredLfpDatum.carrier C M H(datum b)(psi b)(frame b))idx c j fs.
Proof.
  intros[|i]limit rho admitted Y typed order idx c j fs component fit.
  - change(rho=frame 0)in admitted;subst rho.
    destruct(StoredLfpDatum.fit_accessible C M H own cval(StoredContainerCoverage.clauses C M H cval presentations own own_recorded)
      phi _ own_fit)as[bound[grade accessible]].
    exact(StoredLfpAccess.fits_monotone C M H own phi _ bound accessible Y _ typed(Tuples.lfpTuple_mem C M H _ _ _ _)order c component idx j fs fit).
  - set(t:=nth i ns SourcePosTree.defaultTree).
    assert(listed:In t ns)by(apply nth_In;lia).
    assert(entry:SourceNodeOwners.entry ns(S i)=t)by(apply SourceNodeCoordinates.entry_successor).
    pose proof(proj1(Forall_forall _ _)runs t listed)as run.
    destruct admitted as[sigma[accepted keyframe]];fold t in accepted,keyframe;subst rho.
    destruct(SourceNodeHoleSubset.checked C M H TupleExt env model ctx own presentations cover syntax readings levels
      ops ns par phi base xs root own_recorded names members common param_count bindings count stored_count own_fit parameters
      runs parents frames fits contexts G valid(S i)ltac:(lia)ltac:(lia)root_ok(SourceNodeOwners.owner ns par(S i)))as[holeframe satisfied].
    rewrite entry in holeframe,satisfied.
    exact(SourceSignedNodeTransfer.checked C M H TupleExt TreeMeta env model phi mode ctx own foundation
      infer_calls defeq_calls eager_calls root_ok sort normal root base xs fuel ns(SourceNodeOwners.owner ns par(S i))G t
      run depth count(node_bindings t listed)holeframe satisfied sigma accepted Y typed order idx c j fs component fit).
Qed.
End Transfer.
End SourceNodeTransfer.
Print Assumptions SourceNodeTransfer.checked.
