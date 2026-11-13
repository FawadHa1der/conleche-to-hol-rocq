(** Fit transfer uses the actual old positivity derivation with installed
    endpoint valuations. Their contexts reflect to the old model and
    executed inference identifies all parameter readings. No semantic
    service for a pinned checker at the installed environment is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  BlockInstall BlockPositivity CoreReduction CoreKnot SourceClaims NestedPosDeriv
  NestedMonoMotive NestedFrameMotive NestedFieldMono NestedTelescopeMono NestedRootRestriction
  StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredConstructorReading StoredContainerCoverage
  SourceNodeFrameTransfer SourceNodeParameterExtension SourceModelExtension SourceIndependentContextReflection SourceNestedMonotonicity SourceNestedFrameTransfer SourcePosTree SourceNodeRuns SourceNodeList SourceCanonicalNodeGroup SourceNodeMetadata StoredFrameLevels StoredGroupCoordinates StoredContainerGroup SourceFrame SourceOpenBindings SourceVariableBindings HoleMono Family Tuple FlatPosMono NestedSubstitutionReading LevelCompare.
Import ListNotations.
Unset Implicit Arguments.
Module SourceReflectedNodeTransfer.
Import BlockInstallation BlockPositivity CoreReduction CoreKnot NestedPositivity.
Section Transfer.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Variables(env:Env)(model:EnvModel env)(next:Env)(nextval:Name->(Name->nat)->V)(phi:Name->nat)(mode:CheckMode)(ctx:NestCtx)(own:StoredLfpDatum.Data V).
Local Abbreviation cval:=(em_cval model).
Hypothesis growth:SourceModelExtension.Holds env cval next nextval.
Variable presentations:StoredContainerCoverage.Presentations C M H cval.
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H cval presentations).
Hypothesis cover:StoredContainerCoverage.Cover env ctx blocks.
Hypothesis signatures:forall datum,In datum blocks->StoredFormerSignature.Holds C M H datum cval.
Hypothesis syntax:forall datum,In datum blocks->StoredFormerSyntax.Holds env cval datum.
Hypothesis readings:forall datum,In datum blocks->StoredConstructorReading.Holds C M H datum env.
Hypothesis levels:forall datum,In datum blocks->forall m,m<StoredLfpDatum.members datum->forall cv caps,
  Env_find env(StoredLfpDatum.member datum m)=Some(CIInd cv caps)->forall psi,
  cval(StoredLfpDatum.member datum m)(Level_substFn psi(cv_lparams cv)(map LParam(cv_lparams cv)))=cval(StoredLfpDatum.member datum m)psi.
Hypothesis root:RootOk ctx.
Hypothesis infer_calls:forall f d e ty,infer(pureKnot mode f)env d e=ret ty->SourceClaims.Full env model phi d e ty.
Hypothesis defeq_calls:forall f d a b,defeq(pureKnot mode f)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis eager_calls:forall f d a b,defeqE(pureKnot mode f)env d a b=ret true->SourceClaims.DefEq env model phi d a b.
Hypothesis sort:forall fuel d ty u,opEnsureSort(opsAt mode fuel)env d ty=ret u->SourceClaims.Red env model phi d ty(ESort u).
Hypothesis normal:forall fuel d e nf,opWhnf(opsAt mode fuel)env d e=ret nf->SourceClaims.Red env model phi d e nf.
Theorem checked:forall fuel t vars,
  let datum:=SourceNodeList.selected own blocks env(keyName(SourcePosTree.key t))in
  let psi:=UniverseCompare.substFn phi(SourceNodeList.levelParams env(keyName(SourcePosTree.key t)))(keyLevels(SourcePosTree.key t))in
  SourceNodeRuns.Runs(opsAt mode fuel)env ctx t->length vars=hiAt ctx(length(SourcePosTree.ancestor t))->
  SourceOpenBindings.Bound vars->Forall(SourceFrame.Frame(length vars))(keyArgs(SourcePosTree.key t))->
  Forall(SourceVariableBindings.Known vars)(keyArgs(SourcePosTree.key t))->
  SourceIndependentContextReflection.Reflect env next cval nextval phi vars->
  forall r,FlatPositivityMono.HoleFrame ctx(SourcePosTree.ancestor t)(length vars)r->
  (forall rho rho',r rho rho'->Sat nextval next phi(SourceVariableBindings.ContextOf vars)rho /\
    Sat nextval next phi(SourceVariableBindings.ContextOf vars)rho')->forall base small large,
  let parameters:=fun rho=>HoleMonotonicity.consList
    (NestedSubstitutionReading.readValues nextval next phi(length vars)rho(keyArgs(SourcePosTree.key t)))(base rho)in
  (forall rho rho',r rho rho'->
    Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)
      (StoredLfpDatum.indices C M H datum psi(parameters rho))(small rho rho') /\
    Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)
      (StoredLfpDatum.indices C M H datum psi(parameters rho'))(large rho rho'))->
  (forall rho rho',r rho rho'->forall m,m<StoredLfpDatum.members datum->
    Families.FamLe C M(StoredLfpDatum.indices C M H datum psi(parameters rho)m)(small rho rho' m)(large rho rho' m))->
  forall rho rho',r rho rho'->forall c,c<StoredLfpDatum.members datum->forall idx j xs,
    StoredLfpDatum.Fits C M H datum psi(parameters rho)(small rho rho')idx c j xs->
    StoredLfpDatum.Fits C M H datum psi(parameters rho')(large rho rho')idx c j xs.
Proof.
  intros fuel t vars datum psi run depth bound frames known reflected r inherited satisfied base small large params typed order rho rho' related c member idx j xs fit.
  assert(old_satisfied:NestedMonoMotive.Satisfied env model phi vars r).
  { intros sigma tau relation;destruct(satisfied sigma tau relation)as[left right];split;[apply reflected;exact left|apply reflected;exact right]. }
  assert(equal:forall sigma,Sat nextval next phi(SourceVariableBindings.ContextOf vars)sigma->
    NestedSubstitutionReading.readValues nextval next phi(length vars)sigma(keyArgs(SourcePosTree.key t))=
    NestedSubstitutionReading.readValues cval env phi(length vars)sigma(keyArgs(SourcePosTree.key t))).
  { intros sigma sat;exact(proj1(proj2(SourceNodeParameterExtension.checked C M H env model next nextval phi mode ctx own growth
      presentations cover signatures syntax readings infer_calls defeq_calls eager_calls fuel t vars sigma(base sigma)
      run depth bound known reflected sat))). }
  set(old_params:=fun sigma=>HoleMonotonicity.consList
    (NestedSubstitutionReading.readValues cval env phi(length vars)sigma(keyArgs(SourcePosTree.key t)))(base sigma)).
  assert(parameters_equal:forall sigma,Sat nextval next phi(SourceVariableBindings.ContextOf vars)sigma->params sigma=old_params sigma).
  { intros sigma sat;unfold params,old_params;rewrite(equal sigma sat);reflexivity. }
  assert(old_typed:forall sigma tau,r sigma tau->
    Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)
      (StoredLfpDatum.indices C M H datum psi(old_params sigma))(small sigma tau) /\
    Tuples.InTupleSpace C M(StoredLfpDatum.level datum psi)(StoredLfpDatum.width datum)
      (StoredLfpDatum.indices C M H datum psi(old_params tau))(large sigma tau)).
  { intros sigma tau relation;destruct(satisfied sigma tau relation)as[left right].
    rewrite <-(parameters_equal sigma left),<-(parameters_equal tau right);exact(typed sigma tau relation). }
  assert(old_order:forall sigma tau,r sigma tau->forall m,m<StoredLfpDatum.members datum->
    Families.FamLe C M(StoredLfpDatum.indices C M H datum psi(old_params sigma)m)(small sigma tau m)(large sigma tau m)).
  { intros sigma tau relation m limit;rewrite <-(parameters_equal sigma(proj1(satisfied sigma tau relation)));exact(order sigma tau relation m limit). }
  destruct(satisfied rho rho' related)as[left right].
  rewrite(parameters_equal rho left)in fit;rewrite(parameters_equal rho' right).
  exact(SourceNodeFrameTransfer.checked C M H TupleExt TreeMeta env model phi mode ctx own presentations cover
    signatures syntax readings levels root infer_calls defeq_calls eager_calls sort normal fuel t vars
    run depth bound frames known r inherited old_satisfied base small large old_typed old_order rho rho' related c member idx j xs fit).
Qed.
End Transfer.
End SourceReflectedNodeTransfer.
Print Assumptions SourceReflectedNodeTransfer.checked.
