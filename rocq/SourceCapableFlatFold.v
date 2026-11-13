(** The actual source fold preserves complete stored container presentations
    and typed signature coverage through flat/own general blocks as well as every immediate
    arm. Nested auxiliary models remain outside this explicit syntax scope. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics EnvExtend
  BlockParts BlockInstall BlockPositivity BlockTail HoleAcc CoreReduction CoreKnot SourcePins SourceCheckDecl SourceInductiveStage
  SourceFoundation SourceFoundationBasis SourceFoundationValues SourceFoundationAxioms SourceFlatScope GeneralCapableFoundation SourceStoredFoundation SourceCapableFoundation SourceCapableBasis SourceCapableValues SourceCapableAxioms.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCapableFlatFold.
Import BlockInstallation CoreReduction CoreKnot UniformBlockInstall.
Section Foundation.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(fuel:nat)(mode:CheckMode)(pins:list NatWfChecks.NatWfChecks.PinSet).
Let ops:=checkerOps(pureKnot mode fuel).
Hypothesis verified:verifiedChecks mode=true.
Context(OccChoice:P.Meta(V->@HoleAccessibility.Occ V))
  (TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Theorem step:forall env(model:EnvModel env),SourceCapableFoundation.State C M H env model->forall d next,
  SourceFlatScope.declaration ops env d=true->SourceCheckDecl.check mode ops pins env d=ret next->
  exists nextModel:EnvModel next,inhabited(SourceCapableFoundation.State C M H next nextModel).
Proof.
  intros env model old d next scope run;destruct d as[cv|cv value hint|cv value|cv value|kind|block np|k cv].
  - exact(SourceCapableAxioms.step C M H fuel mode verified env model cv next old run).
  - exact(SourceCapableValues.definition C M H fuel mode verified env model old pins cv value hint next run).
  - destruct(SourceCheckDecl.theorem_run mode ops pins env cv value next run)as[hc hv].
    exact(SourceCapableValues.theorem_value C M H fuel mode verified env model old cv value next hc hv).
  - exact(SourceCapableValues.opaque C M H fuel mode verified env model old cv value next run).
  - destruct(SourceCapableBasis.step C M H env model old kind next run)as[nextModel state];exists nextModel;constructor;exact state.
  - destruct(SourceInductiveStage.inductive_run _ _ _ _ _ run)as[[kind[hk hr]]|[hk[hparams[parts[hparts hr]]]]].
    + destruct(SourceCapableBasis.step C M H env model old kind next hr)as[nextModel state];exists nextModel;constructor;exact state.
    + assert(hshape:InductiveBlocks.blockShape np block=Some(InductiveBlocks.toBlockShape parts)).
      { unfold InductiveBlocks.blockParts in hparts;destruct(InductiveBlocks.blockShape np block)as[raw|]eqn:hs;
        try discriminate;inversion hparts;reflexivity. }
      destruct(checkBlock_run _ _ _ _ _ hr)as[hc[hn[q[hp ht]]]].
      destruct(SourceFlatScope.general ops env block np _ q scope hk hshape hp)as[flat own].
      destruct(GeneralCapableFoundation.model C M H env model mode fuel np block _ q next
        hshape old verified hr hp flat own OccChoice TupleExt TreeMeta)as[nextModel[hmodel hgrowth]].
      exists nextModel;exact hmodel.
  - destruct(SourceInductiveStage.quotient_run env k cv next run)as[hp[[hk hb]|[hk he]]].
    + destruct(SourceCapableBasis.step C M H env model old BasisQuot next hb)as[nextModel state];exists nextModel;constructor;exact state.
    + subst next;exists model;constructor;exact old.
Qed.
Theorem fold:forall ds env(model:EnvModel env)next,SourceCapableFoundation.State C M H env model->
  SourceFlatScope.trace mode ops pins env ds=true->SourceCheckDecl.fold mode ops pins env ds=ret next->
  exists nextModel:EnvModel next,inhabited(SourceCapableFoundation.State C M H next nextModel).
Proof.
  induction ds as[|d ds ih];intros env model next old scope run.
  - inversion run;subst next;exists model;constructor;exact old.
  - apply bind_ok in run as[mid[hd rest]].
    destruct(SourceFlatScope.cons _ _ _ _ _ _ _ scope hd)as[here tail].
    destruct(step env model old d mid here hd)as[midModel[midState]].
    exact(ih mid midModel next midState tail rest).
Qed.
Theorem empty_start:forall ds next,SourceFlatScope.trace mode ops pins Env_empty ds=true->
  SourceCheckDecl.checkDeclsPure mode ops pins ds=ret next->
  exists nextModel:EnvModel next,inhabited(SourceCapableFoundation.State C M H next nextModel).
Proof. intros ds next hs hr;exact(fold ds Env_empty(@EnvModel_empty V ST)next(SourceCapableFoundation.empty C M H)hs hr). Qed.
End Foundation.
End SourceCapableFlatFold.
Print Assumptions SourceCapableFlatFold.empty_start.
