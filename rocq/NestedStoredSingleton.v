(** The actual constructed family has unique fitted singleton payloads
    under its executed large-elimination guards, at every satisfied common
    parameter frame. Full nested data are retained throughout. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics HoleAcc
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot BlockHoleFacts
  NestedConstructorConstruction NestedPassFacts NestedStoredDatum NestedStoredPresentation NestedStoredMetadata
  NestedStoredParameters NestedStoredConstructorValue NestedStoredConstructorParams
  SourceSignedFoundation SourceStoredFoundation SourceFoundation SourceServices SourceKnot
  StoredLfpDatum StoredConstructorReading SourceModelExtension StoredCheckedSingletonFields
  LargeEliminationGuard SatisfiedSpine HoleMono FormerCheckFacts.
Import ListNotations.
Unset Implicit Arguments.
Module NestedStoredSingleton.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Constructed.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(prior:SourceSignedFoundation.State C M H env old)
  (mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)(raw:InductiveBlocks.BlockShape)(q:BlockPass)(out:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q out).
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some raw.
Hypothesis verified:verifiedChecks mode=true.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)
  (OccChoice:P.Meta(V->@HoleAccessibility.Occ V))(TreeMeta:P.Meta(Accessibility.BT V)).
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q out result).
Local Abbreviation first:=(NestedConstructorConstruction.first C M H env old mode fuel decl raw q out result).
Local Abbreviation middle:=(NestedConstructorConstruction.middle C M H env old mode fuel decl raw q out result).
Local Abbreviation envC:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Local Abbreviation datum:=(NestedStoredDatum.datum C M H env old mode fuel decl raw q out result).
Local Definition built:=NestedStoredPresentation.constructed C M H env old mode fuel sourceNp decl raw q out result
  shape prior verified TupleExt OccChoice TreeMeta.
Local Definition installed:=SourceFoundation.semantic C M H env old
  (SourceStoredFoundation.foundation C M H env old(SourceSignedFoundation.stored C M H env old prior)).
Local Definition calls psi:=NestedConstructorConstruction.first_calls C M H env old mode fuel decl raw q out result psi mode fuel verified.
Lemma constructor_count:InductiveBlocks.numCtors(passShape q)<=1->forall m,m<StoredLfpDatum.members datum->
  StoredLfpDatum.constructorCount datum m<=1.
Proof.
  intros count m bounded.
  pose proof(NestedStoredMetadata.row C M H env old mode fuel decl raw q out result m bounded)as row.
  rewrite <-(NestedStoredMetadata.row_count C M H env old mode fuel decl raw q out result m _ row).
  pose proof(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _
    (NestedPassFacts.context _ _ _ _ _ _ _(NestedConstructorConstruction.source C M H env old mode fuel decl raw q out result)))as[names rest].
  change(m<length(ctxNames ctx))in bounded;rewrite names in bounded;unfold InductiveBlocks.memberNames in bounded;rewrite length_map in bounded.
  pose proof(LargeEliminationGuard.member_count(InductiveBlocks.bs_members(passShape q))
    (nth m(InductiveBlocks.bs_members(passShape q))InductiveBlocks.defaultMember)(nth_In _ _ bounded))as bound.
  unfold InductiveBlocks.numCtors in count;lia.
Qed.
Theorem unique:InductiveBlocks.bs_large(passShape q)=true->InductiveBlocks.numCtors(passShape q)<=1->
  forall psi rho,StoredLfpDatum.level datum psi=0->StoredLfpDatum.ParameterSat C M H datum psi rho->
  forall m,m<StoredLfpDatum.members datum->forall t,
  P.mem C t(StoredLfpDatum.indices C M H datum psi rho m)->forall j fs j' fs',
  StoredLfpDatum.Fits C M H datum psi rho(StoredLfpDatum.carrier C M H datum psi rho)t m j fs->
  StoredLfpDatum.Fits C M H datum psi rho(StoredLfpDatum.carrier C M H datum psi rho)t m j' fs'->j=j'/\fs=fs'.
Proof.
  intros large count psi rho zero parameters m bounded t index j fs j' fs' fit fit'.
  pose proof(constructor_count count m bounded)as small.
  assert(j=0)by(pose proof(proj1 fit);lia).
  assert(j'=0)by(pose proof(proj1 fit');lia);subst j j'.
  split;[reflexivity|].
  destruct(SatisfiedSpine.telescope(em_cval first)(passEnv q)psi(StoredLfpDatum.params datum psi)rho parameters)
    as[ps[base[commonFit[len equal]]]].
  pose proof(TupleExt _ _ equal)as same;rewrite <-same in parameters,index,fit,fit'.
  assert(psCount:length ps=ctxNumParams ctx)by(rewrite len;exact(NestedStoredDatum.parameters C M H env old mode fuel decl raw q out result psi)).
  destruct(NestedStoredConstructorValue.selected C M H env old mode fuel decl raw q out result m 0(proj1 fit))
    as[cs[cv[nf[row[selected name]]]]].
  destruct(NestedStoredConstructorParams.selected C M H env old mode fuel decl raw q out result m cs row 0 cv nf selected)as[sorts checked].
  rewrite large in checked.
  pose proof(NestedStoredConstructorParams.fitted C M H env old mode fuel decl raw q out result installed verified
    m cs bounded row 0 cv nf selected psi base ps commonFit)as paramFit.
  destruct(StoredConstructorReading.constructors C M H datum envC
    (NestedStoredPresentation.constructors C M H _ _ _ built)m bounded 0(proj1 fit))as[cv'[np'[nf' entry]]].
  pose proof(StoredConstructorReading.lookup C M H datum envC m 0 cv' np' nf' entry)as found.
  pose proof(NestedStoredMetadata.constructor_lookup C M H env old mode fuel decl raw q out result m cs row 0 cv nf selected)as actual.
  rewrite name,actual in found;inversion found;subst cv' np' nf'.
  eapply(StoredCheckedSingletonFields.unique C M H(passEnv q)first envC(em_cval middle)
    (SourceModelExtension.grows _ _ _ _(NestedConstructorConstruction.middle_growth C M H env old mode fuel decl raw q out result))
    (CoreKnot.opsAt mode fuel)datum
    (SourceServices.infer(passEnv q)first(CoreKnot.pureKnot mode fuel)calls)
    (SourceServices.sort(passEnv q)first(CoreKnot.pureKnot mode fuel)calls)
    (NestedStoredPresentation.clause C M H _ _ _ built)(NestedStoredPresentation.signature C M H _ _ _ built)
    (NestedStoredPresentation.syntax C M H _ _ _ built)(NestedStoredPresentation.levels C M H _ _ _ built)
    (NestedStoredPresentation.names_length C M H _ _ _ built)m 0 cv(ctxNumParams ctx)nf entry
    _ _ _ _ _ _ _ _ _ checked bounded psi base ps zero psCount parameters paramFit t fs fs' index fit fit').
Qed.
End Constructed.
End NestedStoredSingleton.
Print Assumptions NestedStoredSingleton.unique.
