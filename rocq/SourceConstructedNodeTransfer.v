(** Local node fit monotonicity for the concrete constructor stage. The
    executed old positivity proof supplies semantic transfer, while all
    parameter vectors and relation endpoints use the installed model.
    Every checker service and reflection premise is derived from Result. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot FormerLookupFacts AcceptedBlockFrames LevelCompare SourceFrame
  NestedConstructorConstruction NestedPassFacts NestedContextReindex SourceConstructorContext
  SourceConstructedContextReflection SourceSignedFoundation SourceSignedContext StoredPresentationVisibility StoredContainerCoverage
  StoredLfpDatum StoredFamilySelection SourceInductiveNodeSelection SourceCanonicalNodeGroup SourcePosTree SourceNodeRuns SourceNodeList
  SourceConstructedNodeData SourceConstructedForestReflection SourceExecutedNodeRuns SourcePassVisitForest SourceReflectedNodeVisitUniform
  NestedPosDeriv NestedPosRecords NestedNodeRecords NestedVisitOrder StoredConstructorReading SourceFramedReading
  SourceReflectedNodeTransfer NestedRootContext StoredFormerLevels Family FlatPosMono
  SourceNodeReadyMotive SourceNodeAdmission SourceStackBindings SourceKnot SourceServices SourceVariableBindings
  StoredGroupValues NestedSubstitutionReading HoleMono FlatTeleAcc Tuple Access.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedNodeTransfer.
Import BlockInstallation BlockPositivity UniformBlockInstall NestedPositivity.
Section Constructed.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Variables(env:Env)(old:EnvModel env)(prior:SourceSignedFoundation.State C M H env old)
  (mode:CheckMode)(fuel:nat)(decl:list ConstantInfo)(raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q out).
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result).
Local Abbreviation holes:=(NestedConstructorConstruction.holes C M H env old mode fuel decl raw q out result).
Local Abbreviation root:=(ctxParams ctx++holes).
Local Abbreviation first:=(NestedConstructorConstruction.first C M H env old mode fuel decl raw q out result).
Local Abbreviation middle:=(NestedConstructorConstruction.middle C M H env old mode fuel decl raw q out result).
Local Abbreviation envC:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Local Abbreviation signed:=(SourceConstructedContextReflection.signed C M H env old prior mode fuel decl raw q out result).
Local Abbreviation presentations:=(StoredPresentationVisibility.presentations C M H(passEnv q)(em_cval first)
  (SourceSignedContext.recorded C M H _ _ _ signed)).
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H(em_cval first)presentations).
Hypothesis verified:verifiedChecks mode=true.
Theorem checked:forall own phi trees t,
  SourcePassVisitForest.Execution(CoreKnot.opsAt mode fuel)q ctx holes trees->In t(SourcePosTree.forest trees)->
  let datum:=SourceNodeList.selected own blocks envC(keyName(SourcePosTree.key t))in
  let psi:=LevelCompare.UniverseCompare.substFn phi(SourceNodeList.levelParams envC(keyName(SourcePosTree.key t)))(keyLevels(SourcePosTree.key t))in
  let prog:=SourcePosTree.ancestor t in let vars:=SourceStackBindings.vars ctx root prog in
  forall r,FlatPositivityMono.HoleFrame ctx prog(length vars)r->
  (forall rho tau,r rho tau->Sat(em_cval middle)envC phi(SourceVariableBindings.ContextOf vars)rho /\
    Sat(em_cval middle)envC phi(SourceVariableBindings.ContextOf vars)tau)->forall base small large,
  let params:=fun rho=>HoleMonotonicity.consList
    (NestedSubstitutionReading.readValues(em_cval middle)envC phi(length vars)rho(keyArgs(SourcePosTree.key t)))(base rho)in
  (forall rho tau,r rho tau->
    Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)
      (StoredLfpDatum.indices C M H datum psi(params rho))(small rho tau) /\
    Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)
      (StoredLfpDatum.indices C M H datum psi(params tau))(large rho tau))->
  (forall rho tau,r rho tau->forall m,m<StoredLfpDatum.members datum->
    Families.FamLe C M(StoredLfpDatum.indices C M H datum psi(params rho)m)(small rho tau m)(large rho tau m))->
  forall rho tau,r rho tau->forall c,c<StoredLfpDatum.members datum->forall idx j xs,
    StoredLfpDatum.Fits C M H datum psi(params rho)(small rho tau)idx c j xs->
    StoredLfpDatum.Fits C M H datum psi(params tau)(large rho tau)idx c j xs.
Proof.
  intros own phi trees t execution inside datum psi prog vars r inherited satisfied base small large params typed order rho tau related c member idx j xs fit.
  pose proof(proj1(Forall_forall _ _)(SourceExecutedNodeRuns.checked _ _ _ _ _ execution)t inside)as run.
  pose proof(proj1(Forall_forall _ _)(SourceConstructedForestReflection.checked C M H env old prior mode fuel decl raw q out result verified phi trees execution)t inside)
    as[reflected[bound known]].
  fold vars in reflected,bound,known.
  pose proof(NestedConstructorConstruction.source C M H env old mode fuel decl raw q out result)as facts.
  pose proof(NestedPassFacts.context _ _ _ _ _ _ _ facts)as context_run.
  assert(depth:length root=hiAt ctx 0)by(exact(AcceptedBlockFrames.depth _ _ _ _ _ context_run)).
  assert(size:length vars=hiAt ctx(length prog))by(apply SourceStackBindings.depth;exact depth).
  assert(frames:Forall(SourceFrame.Frame(length vars))(keyArgs(SourcePosTree.key t))).
  { rewrite size;exact(SourceNodeAdmission.key_frames(passEnv q)mode ctx root fuel t run depth(conj bound known)). }
  assert(unique:NoDup(ctxNames ctx)).
  { apply(NestedPassFacts.names_unique _ _ _ _ _ _ _ facts).
    destruct(checkBlock_run _ _ _ _ _(NestedConstructorConstruction.accepted_run C M H env old mode fuel decl raw q out result))as[ctors[unique rest]];exact unique. }
  assert(root_ok:RootOk ctx).
  { exact(NestedRootContext.checked _ _ _ _ _ _ _ _ _(NestedPassFacts.formers _ _ _ _ _ _ _ facts)context_run unique). }
  assert(data_equal:datum=SourceNodeList.selected own blocks(passEnv q)(keyName(SourcePosTree.key t))).
  { symmetry;exact(SourceConstructedNodeData.selection C M H env old prior mode fuel decl raw q out result own _). }
  assert(level_equal:psi=LevelCompare.UniverseCompare.substFn phi(SourceNodeList.levelParams(passEnv q)(keyName(SourcePosTree.key t)))(keyLevels(SourcePosTree.key t))).
  { unfold psi;rewrite <-(SourceConstructedNodeData.levels C M H env old prior mode fuel decl raw q out result own t run);reflexivity. }
  rewrite data_equal,level_equal in *.
  exact(SourceReflectedNodeTransfer.checked C M H TupleExt TreeMeta(passEnv q)first envC(em_cval middle)phi mode ctx own
    (SourceConstructorContext.constructor_extension C M H env old mode fuel decl raw q out result)
    presentations(SourceSignedContext.coverage C M H _ _ _ signed)(SourceSignedContext.signatures C M H _ _ _ signed)
    (SourceSignedContext.syntax C M H _ _ _ signed)(SourceSignedContext.readings C M H _ _ _ signed)
    ltac:(intros d hd m hm cv caps found;exact(StoredFormerLevels.named(passEnv q)(em_cval first)d
      (SourceSignedContext.levels C M H _ _ _ signed d hd)m cv caps hm found))root_ok
    ltac:(intros f;exact(SourceKnot.infer_sound _ _ _ _(NestedConstructorConstruction.first_calls C M H env old mode fuel decl raw q out result phi mode f verified)))
    ltac:(intros f;exact(SourceKnot.defeq_sound _ _ _ _(NestedConstructorConstruction.first_calls C M H env old mode fuel decl raw q out result phi mode f verified)))
    ltac:(intros f;exact(SourceKnot.eager_sound _ _ _ _(NestedConstructorConstruction.first_calls C M H env old mode fuel decl raw q out result phi mode f verified)))
    ltac:(intros f;exact(SourceServices.sort(passEnv q)first(CoreKnot.pureKnot mode f)(fun psi=>NestedConstructorConstruction.first_calls C M H env old mode fuel decl raw q out result psi mode f verified)phi))
    ltac:(intros f;exact(SourceKnot.whnf_sound _ _ _ _(NestedConstructorConstruction.first_calls C M H env old mode fuel decl raw q out result phi mode f verified)))
    fuel t vars run size bound frames known reflected r inherited satisfied base small large typed order rho tau related c member idx j xs fit).
Qed.
End Constructed.
End SourceConstructedNodeTransfer.
Print Assumptions SourceConstructedNodeTransfer.checked.
