(** Constructor-fit transfer from a fully admitted node valuation to
    the actual node frame. Recorded width and executed N2 checks supply
    all-component index equality. The hole relation is consumed exactly
    as derived by SourceNodeHoleSubset. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics LevelCompare
  BlockInstall BlockPositivity CoreReduction CoreKnot SourceClaims StoredLfpDatum StoredContainerCoverage
  StoredPresentationVisibility SourceSignedContext SourcePosTree SourceNodeRuns SourceNodeList
  SourceCanonicalNodeGroup SourceNodeBindingMotive SourceNodeAdmission SourceSignedNodeAdmission SourceNodeAdmissible SourceNodeAncestorFrame SourceNodeFrameTransfer SourceNodeValuation SourceStackBindings StoredFormerLevels SourceFrame SourceOpenBindings SourceVariableBindings OpenTyping HoleMono NestedMonoMotive FlatPosMono NestedSubstitutionReading Access Tuple Family NestedPosDeriv.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSignedNodeTransfer.
Import BlockInstallation BlockPositivity CoreReduction CoreKnot NestedPositivity.
Section Transfer.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(mode:CheckMode)(ctx:NestCtx)(own:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Variable foundation:SourceSignedContext.Holds C M H env cval ctx.
Let presentations:=StoredPresentationVisibility.presentations C M H env cval
  (SourceSignedContext.recorded C M H env cval ctx foundation).
Let blocks:=StoredContainerCoverage.blocks C M H cval presentations.
Hypothesis infer_calls:forall f d e ty,infer(pureKnot mode f)env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis defeq_calls:forall f d a b,defeq(pureKnot mode f)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis eager_calls:forall f d a b,defeqE(pureKnot mode f)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis root_ok:RootOk ctx.
Hypothesis sort:forall fuel d ty u,opEnsureSort(opsAt mode fuel)env d ty=ret u->SourceClaims.Red env model phi d ty(ESort u).
Hypothesis normal:forall fuel d e nf,opWhnf(opsAt mode fuel)env d e=ret nf->SourceClaims.Red env model phi d e nf.
Theorem checked:forall root base xs fuel ns owner G t,
  let datum:=SourceNodeList.selected own blocks env(keyName(SourcePosTree.key t))in
  let psi:=UniverseCompare.substFn phi(SourceNodeList.levelParams env(keyName(SourcePosTree.key t)))(keyLevels(SourcePosTree.key t))in
  let prog:=SourcePosTree.ancestor t in
  let vars:=SourceStackBindings.vars ctx root prog in
  let actual:=SourceNodeList.nodeFrame C M H cval env ctx phi base xs t in
  let trueVal:=SourceNodeValuation.trueVal C M H cval env phi ctx base xs prog in
  let R:=fun sigma tau=>SourceNodeAdmissible.Val C M H cval env ctx own blocks ns phi base xs root owner G prog sigma /\tau=trueVal in
  SourceNodeRuns.Runs(opsAt mode fuel)env ctx t->length root=hiAt ctx 0->ctxNumParams ctx<=length xs->
  SourceNodeBindingMotive.Node ctx root t->
  FlatPositivityMono.HoleFrame ctx prog(hiAt ctx(length prog))R->NestedMonoMotive.Satisfied env model phi vars R->
  forall sigma,SourceNodeAdmissible.Val C M H cval env ctx own blocks ns phi base xs root owner G prog sigma->forall Y,
  Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum psi actual)Y->
  Tuples.TupleLe C M(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum psi actual)Y(StoredLfpDatum.carrier C M H datum psi actual)->
  forall idx c j fs,c<StoredLfpDatum.width datum->
  StoredLfpDatum.Fits C M H datum psi(SourceNodeAdmissible.keyFrame C M H cval env ctx phi base prog sigma(keyArgs(SourcePosTree.key t)))Y idx c j fs->
  StoredLfpDatum.Fits C M H datum psi actual(StoredLfpDatum.carrier C M H datum psi actual)idx c j fs.
Proof.
  intros root base xs fuel ns owner G t datum psi prog vars actual trueVal R run depth count bindings holeframe satisfied sigma admitted Y typed order idx c j fs component fit.
  pose proof(SourceSignedContext.coverage C M H env cval ctx foundation)as cover.
  destruct(SourceCanonicalNodeGroup.selected C M H env ctx cval own presentations cover _ t run)as[selected[recorded group]].
  fold datum in selected,recorded,group.
  pose proof(SourceSignedContext.widths C M H env cval ctx foundation datum recorded)as width.
  pose proof(SourceNodeAdmission.key_frames env mode ctx root fuel t run depth bindings)as frames.
  assert(size:length vars=hiAt ctx(length prog))by(apply SourceStackBindings.depth;exact depth).
  set(params:=fun rho=>SourceNodeAdmissible.keyFrame C M H cval env ctx phi base prog rho(keyArgs(SourcePosTree.key t))).
  assert(actual_params:params trueVal=actual).
  { symmetry;exact(SourceNodeAncestorFrame.reading C M H TupleExt cval env ctx phi base xs t count(proj1(proj2(proj2 run)))frames). }
  assert(equal:forall rho,SourceNodeAdmissible.Val C M H cval env ctx own blocks ns phi base xs root owner G prog rho->
    forall m,m<StoredLfpDatum.width datum->StoredLfpDatum.indices C M H datum psi(params rho)m=StoredLfpDatum.indices C M H datum psi actual m).
  { intros rho accepted.
    assert(witness:SourceNodeAdmission.Witness C M H env model phi ctx root base xs t(params rho)).
    { exists rho;split;[exact(SourceNodeAdmissible.satisfied C M H _ _ _ _ _ _ _ _ _ _ _ _ _ _ accepted)|split].
      - exact(SourceNodeAdmissible.agree C M H _ _ _ _ _ _ _ _ _ _ _ _ _ _ accepted).
      - reflexivity. }
    exact(proj2(SourceSignedNodeAdmission.checked C M H TupleExt env model phi mode ctx own foundation infer_calls defeq_calls eager_calls
      root base xs fuel t(params rho)run depth count bindings witness)). }
  assert(candidate:forall rho tau,R rho tau->
    Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum psi(params rho))Y /\
    Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)(StoredLfpDatum.indices C M H datum psi(params tau))
      (StoredLfpDatum.carrier C M H datum psi actual)).
  { intros rho tau[accepted ->];rewrite actual_params;split;[|apply(Tuples.lfpTuple_mem C M H)].
    intros m bound;rewrite(equal rho accepted m bound);exact(typed m bound). }
  assert(compared:forall rho tau,R rho tau->forall m,m<StoredLfpDatum.members datum->
    Families.FamLe C M(StoredLfpDatum.indices C M H datum psi(params rho)m)(Y m)
      (StoredLfpDatum.carrier C M H datum psi actual m)).
  { intros rho tau[accepted ->]m bound;rewrite(equal rho accepted m ltac:(rewrite width;exact bound)).
    exact(order m ltac:(rewrite width;exact bound)). }
  destruct bindings as[bound known].
  pose proof(SourceNodeFrameTransfer.checked C M H TupleExt TreeMeta env model phi mode ctx own presentations cover
    (SourceSignedContext.signatures C M H env cval ctx foundation)(SourceSignedContext.syntax C M H env cval ctx foundation)
    (SourceSignedContext.readings C M H env cval ctx foundation)
    ltac:(intros d hd m hm cv caps found;exact(StoredFormerLevels.named env cval d(SourceSignedContext.levels C M H env cval ctx foundation d hd)m cv caps hm found))
    root_ok infer_calls defeq_calls eager_calls sort normal fuel t vars run size bound ltac:(rewrite size;exact frames)known R
    ltac:(rewrite size;exact holeframe)satisfied(fun _=>base)(fun _ _=>Y)(fun _ _=>StoredLfpDatum.carrier C M H datum psi actual))as transfer.
  unfold SourceNodeAdmissible.keyFrame in params;rewrite size in transfer;fold params in transfer.
  specialize(transfer candidate compared sigma trueVal(conj admitted eq_refl)c ltac:(change(c<StoredLfpDatum.members datum);rewrite <-width;exact component)idx j fs fit).
  change(StoredLfpDatum.Fits C M H datum psi(params trueVal)(StoredLfpDatum.carrier C M H datum psi actual)idx c j fs)in transfer.
  rewrite actual_params in transfer;exact transfer.
Qed.
End Transfer.
End SourceSignedNodeTransfer.
Print Assumptions SourceSignedNodeTransfer.checked.
