(** Fitted own constructors and returned recursor classes use the same
    concrete pass forest. Visit selection follows execution; retained
    field semantics follows the exact stored constructor datum. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics Tuple HoleMono FlatTeleAcc
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail CoreKnot
  SourceSignedFoundation SourceStoredFoundation SourceFoundation NestedConstructorConstruction NestedStoredDatum
  NestedRootData NestedPosDeriv NestedPosRecords NestedVisitOrder SourcePosTree SourceFramedReading StoredLfpDatum
  SourcePassVisitForest SourceConstructedPassForest SourceConstructedRootVisit
  SourceReturnedClassCoverage SourceRecursorWitness.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedCallForest.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall NestedPositivity.
Section Constructed.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Context(TupleExt:forall f g:nat->V,(forall n,f n=g n)->f=g).
Variables(env:Env)(old:EnvModel env)(prior:SourceSignedFoundation.State C M H env old)
  (mode:CheckMode)(fuel sourceNp:nat)(decl:list ConstantInfo)(raw:InductiveBlocks.BlockShape)(q:BlockPass)(final:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q final).
Hypothesis shape:InductiveBlocks.blockShape sourceNp decl=Some raw.
Hypothesis verified:verifiedChecks mode=true.
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q final result).
Local Abbreviation holes:=(NestedConstructorConstruction.holes C M H env old mode fuel decl raw q final result).
Local Abbreviation data:=(NestedConstructorConstruction.data C M H env old mode fuel decl raw q final result).
Local Abbreviation first:=(NestedConstructorConstruction.first C M H env old mode fuel decl raw q final result).
Local Abbreviation middle:=(NestedConstructorConstruction.middle C M H env old mode fuel decl raw q final result).
Local Abbreviation envC:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Local Abbreviation own:=(NestedStoredDatum.datum C M H env old mode fuel decl raw q final result).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Local Definition installed:=SourceFoundation.semantic C M H env old
  (SourceStoredFoundation.foundation C M H env old(SourceSignedFoundation.stored C M H env old prior)).
Theorem checked:exists trees,
  NestedPosRecords.TreeRec ops(passEnv q)ctx(passTable q)trees /\
  SourcePassVisitForest.Execution ops q ctx holes trees /\
  (forall phi params Y t m j fs,StoredLfpDatum.ParameterSat C M H own phi params->
    Tuples.InTupleSpace C M(StoredLfpDatum.level own phi)(StoredLfpDatum.width own)
      (StoredLfpDatum.indices C M H own phi params)Y->
    m<StoredLfpDatum.members own->StoredLfpDatum.Fits C M H own phi params Y t m j fs->
    exists d visits,nth_error(nth m data[])j=Some d /\
      NestedRootData.Checked ops(passEnv q)ctx holes d /\
      PosD ops(passEnv q)ctx(tele[](hiAt ctx 0)(NestedRootData.arity d)0(NestedRootData.crest d)
        (NestedRootData.kinds d)(NestedRootData.fields d)(NestedRootData.result d))visits /\
      NestedVisitOrder.Included visits trees /\In(NestedRootData.record ctx d)(passTable q) /\
      SourceFramedReading.At(passEnv q)first phi(StoredLfpDatum.frame C M H own phi params Y)(hiAt ctx 0)(NestedRootData.crest d) /\
      HoleMonotonicity.SpineFit(em_cval middle)envC phi(StoredLfpDatum.frame C M H own phi params Y)
        (FlatTelescopeAccessibility.readFields(hiAt ctx 0)(NestedRootData.fields d))fs) /\
  forall checkedEnv nested block out g pre gens,
  SourceRecursorWitness.Facts ops checkedEnv(passShape q)nested(passParams q)(passTable q)
    (passReading q)(passClasses q)(passFormers q)block out g pre gens->
  forall c,c<length out->exists b,
    SourceReturnedClassCoverage.Related ops(passEnv q)checkedEnv(passShape q)
      (map cv_type(passFormers q))ctx out(SourcePosTree.forest trees)c b.
Proof.
  destruct(SourceConstructedPassForest.checked C M H env old prior mode fuel decl raw q final result)
    as[trees[records[execution[ownVisits coverage]]]].
  exists trees;split;[exact records|split;[exact execution|split;[|exact coverage]]].
  intros phi params Y t m j fs parameterSat typed member fit.
  destruct(SourceConstructedRootVisit.checked C M H TupleExt env old mode fuel sourceNp decl raw q final result
    shape installed verified phi params Y t m j fs parameterSat typed member fit)
    as[d[ignored[selected[datum[oldWalk[recorded[crest fields]]]]]]].
  destruct(ownVisits m d(nth_error_In _ _ selected))as[visits[walk included]].
  exists d,visits;exact(conj selected(conj datum(conj walk(conj included(conj recorded(conj crest fields)))))).
Qed.
End Constructed.
End SourceConstructedCallForest.
Print Assumptions SourceConstructedCallForest.checked.
