(** Node zero's candidate admission is constructed from the same actual
    former/constructor Result. The complete stored presentation supplies
    true hole readings; accepted annotations supply candidate satisfaction. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Access Syntax Denotes Semantics Tuple
  BlockParts BlockInstall BlockPositivity BlockTail CoreKnot BlockHoleFacts HoleAcc
  NestedConstructorConstruction NestedPassFacts NestedStoredDatum NestedStoredPresentation NestedStoredMetadata
  NestedStoredHoleContext SourceSignedFoundation SourceStoredFoundation SourceFoundation
  StoredLfpDatum SourceRootValuation SourceRootMemberHole SourceRootCandidateAdmission SourceConstructedRootContext
  SourceNodeAdmissible SourcePosTree NestedPosDeriv NestedRec NestedContextReindex SourceConstructorContext SourceContextValuation.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedRootAdmission.
Import BlockInstallation BlockPositivity UniformBlockInstall.
Section Constructed.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g)
  (OccChoice:P.Meta(V->@HoleAccessibility.Occ V))(TreeMeta:P.Meta(Accessibility.BT V)).
Variables(env:Env)(old:EnvModel env)(prior:SourceSignedFoundation.State C M H env old)
  (mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)(raw:InductiveBlocks.BlockShape)(q:BlockPass)(final:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q final).
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some raw.
Hypothesis verified:verifiedChecks mode=true.
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q final result).
Local Abbreviation holes:=(NestedConstructorConstruction.holes C M H env old mode fuel decl raw q final result).
Local Abbreviation middle:=(NestedConstructorConstruction.middle C M H env old mode fuel decl raw q final result).
Local Abbreviation envC:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Local Abbreviation own:=(NestedStoredDatum.datum C M H env old mode fuel decl raw q final result).
Local Definition installed:=SourceFoundation.semantic C M H env old
  (SourceStoredFoundation.foundation C M H env old(SourceSignedFoundation.stored C M H env old prior)).
Local Definition presentation:=NestedStoredPresentation.constructed C M H env old mode fuel sourceNp decl raw q final result
  shape prior verified TupleExt OccChoice TreeMeta.
Lemma common:forall m cv caps,m<StoredLfpDatum.members own->
  Env_find envC(StoredLfpDatum.member own m)=Some(CIInd cv caps)->cv_lparams cv=ctxLps ctx.
Proof.
  intros m cv caps bound found.
  pose proof(NestedStoredMetadata.member_lookup C M H env old mode fuel decl raw q final result m bound)as actual.
  rewrite found in actual;inversion actual;subst cv.
  exact(NestedStoredMetadata.member_levels C M H env old mode fuel sourceNp decl raw q final result shape m bound).
Qed.
Theorem checked:forall blocks ns phi base xs owner G Y,
  ctxNumParams ctx<=length xs->
  StoredLfpDatum.ParameterSat C M H own phi(SourceRootValuation.parameters ctx base xs)->
  Tuples.InTupleSpace C M(StoredLfpDatum.level own phi)(StoredLfpDatum.width own)
    (StoredLfpDatum.indices C M H own phi(SourceRootValuation.parameters ctx base xs))Y->
  SourceNodeAdmissible.Val C M H(em_cval middle)envC ctx own blocks ns phi base xs(ctxParams ctx++holes)owner
    (NestedRecursion.addOwn C M G 0(StoredLfpDatum.width own)
      (StoredLfpDatum.indices C M H own phi(SourceRootValuation.parameters ctx base xs))Y)[]
    (StoredLfpDatum.frame C M H own phi(SourceRootValuation.parameters ctx base xs)Y).
Proof.
  intros blocks ns phi base xs owner G Y count parameterSat typed.
  pose proof(NestedConstructorConstruction.source C M H env old mode fuel decl raw q final result)as facts.
  pose proof(NestedPassFacts.context _ _ _ _ _ _ _ facts)as contextRun.
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ contextRun)as[_[_[_[parameterCount holeRun]]]].
  apply(SourceRootCandidateAdmission.checked C M H(em_cval middle)envC ctx own blocks ns phi base xs(ctxParams ctx++holes)
    eq_refl ltac:(rewrite NestedStoredDatum.width;apply Nat.le_refl)).
  - exact(SourceConstructedRootContext.arities C M H env old mode fuel decl raw q final result phi).
  - intros m bound.
    exact(SourceRootMemberHole.reading C M H envC middle ctx own
      (NestedStoredPresentation.clause C M H _ _ _ presentation)
      (NestedStoredPresentation.signature C M H _ _ _ presentation)
      (NestedStoredPresentation.syntax C M H _ _ _ presentation)
      (NestedStoredPresentation.levels C M H _ _ _ presentation)eq_refl eq_refl common parameterCount
      (NestedStoredHoleContext.parameters_bound C M H env old mode fuel decl raw q final result installed verified)
      phi base xs [] m count(NestedStoredDatum.parameters C M H env old mode fuel decl raw q final result phi)parameterSat bound).
  - exact typed.
  - exact(proj2(SourceConstructedRootContext.satisfied C M H env old mode fuel decl raw q final result
      installed verified TupleExt phi _ Y parameterSat typed)).
Qed.
Theorem reindexed:forall blocks ns phi base xs owner G Y,
  ctxNumParams ctx<=length xs->
  StoredLfpDatum.ParameterSat C M H own phi(SourceRootValuation.parameters ctx base xs)->
  Tuples.InTupleSpace C M(StoredLfpDatum.level own phi)(StoredLfpDatum.width own)
    (StoredLfpDatum.indices C M H own phi(SourceRootValuation.parameters ctx base xs))Y->
  SourceNodeAdmissible.Val C M H(em_cval middle)envC(NestedContextReindex.withFind ctx(Env_find envC))
    own blocks ns phi base xs(ctxParams ctx++holes)owner
    (NestedRecursion.addOwn C M G 0(StoredLfpDatum.width own)
      (StoredLfpDatum.indices C M H own phi(SourceRootValuation.parameters ctx base xs))Y)[]
    (StoredLfpDatum.frame C M H own phi(SourceRootValuation.parameters ctx base xs)Y).
Proof.
  intros blocks ns phi base xs owner G Y count parameterSat typed.
  apply(proj1(SourceContextValuation.valuation C M H(em_cval middle)envC ctx(Env_find envC)phi base xs
    own blocks ns(ctxParams ctx++holes)
    (proj1(SourceConstructorContext.observations C M H env old prior mode fuel decl raw q final result))owner _ [] _)).
  exact(checked blocks ns phi base xs owner G Y count parameterSat typed).
Qed.
End Constructed.
End SourceConstructedRootAdmission.
Print Assumptions SourceConstructedRootAdmission.checked.
Print Assumptions SourceConstructedRootAdmission.reindexed.
