(** Actual source-node constructor transfer. The stored family and its
    constructor rows are selected from the executed frame derivation;
    full mutual positivity induction supplies telescope monotonicity. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics
  BlockInstall BlockPositivity CoreReduction CoreKnot SourceClaims NestedPosDeriv
  NestedMonoMotive NestedFrameMotive NestedFieldMono NestedTelescopeMono NestedRootRestriction
  StoredLfpDatum StoredFormerSignature StoredFormerSyntax StoredConstructorReading StoredContainerCoverage
  SourceNestedMonotonicity SourceNestedFrameTransfer SourcePosTree SourceNodeRuns SourceNodeList SourceCanonicalNodeGroup SourceNodeMetadata StoredFrameLevels StoredGroupCoordinates StoredContainerGroup SourceFrame SourceOpenBindings SourceVariableBindings HoleMono Family Tuple FlatPosMono NestedSubstitutionReading LevelCompare.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeFrameTransfer.
Import BlockInstallation BlockPositivity CoreReduction CoreKnot NestedPositivity.
Section Transfer.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)(TreeMeta:P.Meta(Accessibility.BT V)).
Variables(env:Env)(model:EnvModel env)(phi:Name->nat)(mode:CheckMode)(ctx:NestCtx)(own:StoredLfpDatum.Data V).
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
  forall r,FlatPositivityMono.HoleFrame ctx(SourcePosTree.ancestor t)(length vars)r->
  NestedMonoMotive.Satisfied env model phi vars r->forall base small large,
  let parameters:=fun rho=>HoleMonotonicity.consList
    (NestedSubstitutionReading.readValues cval env phi(length vars)rho(keyArgs(SourcePosTree.key t)))(base rho)in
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
  intros fuel t vars datum psi run depth bound frames known r inherited satisfied base small large params typed order rho rho' related c member idx j xs fit.
  destruct(SourceCanonicalNodeGroup.selected C M H env ctx cval own presentations cover _ t run)as[selected[recorded group]].
  fold datum in selected,recorded,group.
  destruct run as[deriv[named rest]].
  destruct(SourceNodeMetadata.parts _ _ _ _ _ _ _ _ deriv)as[cs[container[collected[head_run walked]]]].
  destruct(StoredFrameLevels.checked C M H env ctx cval datum(syntax datum recorded)(readings datum recorded)
    (StoredContainerCoverage.block_metadata env ctx blocks cover datum recorded)
    (StoredContainerCoverage.find_matches env ctx blocks cover)(opsAt mode fuel)_ _ _ _ cs _ _ _ _ group container collected walked)
    as[lps[unique[arity[counts[common row_levels]]]]].
  assert(key_levels:SourceNodeList.levelParams env(keyName(SourcePosTree.key t))=lps).
  { destruct(StoredGroupCoordinates.member V datum(keyName(SourcePosTree.key t))
      (StoredContainerCoverage.names_length C M H cval presentations datum recorded)
      ltac:(apply(StoredContainerGroup.complete _ _ _ _ _ _ group);exact named))as[mb mn].
    destruct(common _ mb)as[cv[caps[found levels']]].
    rewrite mn in found;unfold SourceNodeList.levelParams;rewrite found;exact levels'. }
  unfold psi in *;rewrite key_levels in *.
  pose proof(SourceNestedMonotonicity.derived C M H TupleExt TreeMeta env model phi mode fuel ctx presentations cover
    signatures syntax readings levels root infer_calls defeq_calls eager_calls(sort fuel)(normal fuel)_ _ walked)as rows.
  cbn[SourceNestedMonotonicity.Result]in rows;rewrite <-depth in group,head_run,rows.
  exact(SourceNestedFrameTransfer.constructor C M H env model phi mode fuel ctx datum
    (StoredContainerCoverage.clauses C M H cval presentations datum recorded)(signatures datum recorded)(syntax datum recorded)
    (readings datum recorded)(StoredContainerCoverage.block_metadata env ctx blocks cover datum recorded)
    (StoredContainerCoverage.find_matches env ctx blocks cover)infer_calls defeq_calls eager_calls(sort fuel)(normal fuel)
    vars _ _ _ _ cs lps depth group container collected unique arity counts common row_levels bound frames known head_run rows base
    r inherited satisfied small large typed order rho rho' related c member idx j xs fit).
Qed.
End Transfer.
End SourceNodeFrameTransfer.
Print Assumptions SourceNodeFrameTransfer.checked.
