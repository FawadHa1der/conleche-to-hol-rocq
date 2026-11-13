(** The prior foundation and the same accepted constructor Result fix one
    actual node forest. Its context is identified by execution, and both
    root-visit inclusion and returned-class coverage use this witness. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail CoreKnot FormerCheckFacts
  CachedBlockStatic SourceInstalledInvariant SourceSignedFoundation SourceStoredFoundation SourceFoundation
  NestedConstructorConstruction NestedPassFacts NestedRootData NestedPosDeriv NestedPosRecords NestedVisitOrder
  SourcePosTree SourcePassVisitForest SourceReturnedClassCoverage SourceRecursorWitness.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedPassForest.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall NestedPositivity.
Section Constructed.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(prior:SourceSignedFoundation.State C M H env old)
  (mode:CheckMode)(fuel:nat)(decl:list ConstantInfo)(raw:InductiveBlocks.BlockShape)(q:BlockPass)(final:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q final).
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q final result).
Local Abbreviation holes:=(NestedConstructorConstruction.holes C M H env old mode fuel decl raw q final result).
Local Abbreviation data:=(NestedConstructorConstruction.data C M H env old mode fuel decl raw q final result).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Local Definition installed:=SourceFoundation.semantic C M H env old
  (SourceStoredFoundation.foundation C M H env old(SourceSignedFoundation.stored C M H env old prior)).
Theorem checked:exists trees,
  NestedPosRecords.TreeRec ops(passEnv q)ctx(passTable q)trees /\
  SourcePassVisitForest.Execution ops q ctx holes trees /\
  (forall m d,In d(nth m data[])->exists visits,
    PosD ops(passEnv q)ctx(tele[](hiAt ctx 0)(NestedRootData.arity d)0(NestedRootData.crest d)
      (NestedRootData.kinds d)(NestedRootData.fields d)(NestedRootData.result d))visits /\
    NestedVisitOrder.Included visits trees) /\
  forall envC nested block out g pre gens,
  SourceRecursorWitness.Facts ops envC(passShape q)nested(passParams q)(passTable q)
    (passReading q)(passClasses q)(passFormers q)block out g pre gens->
  forall c,c<length out->exists b,
    SourceReturnedClassCoverage.Related ops(passEnv q)envC(passShape q)
      (map cv_type(passFormers q))ctx out(SourcePosTree.forest trees)c b.
Proof.
  assert(static:CachedBlockStatic.Holds env).
  { constructor;[exact(SourceInstalledInvariant.scoped C M H env old installed)|
      exact(SourceInstalledInvariant.rules C M H env old installed)|
      exact(SourceInstalledInvariant.rhs C M H env old installed)|
      exact(SourceInstalledInvariant.table_scope C M H env old installed)]. }
  destruct(checkBlock_run _ _ _ _ _
    (NestedConstructorConstruction.accepted_run C M H env old mode fuel decl raw q final result))as[constructors[names more]].
  assert(unique:NoDup(InductiveBlocks.memberNames raw))by(apply FormerCheckFacts.name_nodup_true;exact names).
  destruct(SourcePassVisitForest.source mode fuel env raw(InductiveBlocks.blockRawRec raw)q static unique
    (NestedConstructorConstruction.pass C M H env old mode fuel decl raw q final result))
    as[actual[actualHoles[trees[context[records[execution[visits coverage]]]]]]].
  pose proof(NestedConstructorConstruction.source C M H env old mode fuel decl raw q final result)as facts.
  rewrite(NestedPassFacts.context _ _ _ _ _ _ _ facts)in context;inversion context;subst actual actualHoles.
  exists trees;split;[exact records|split;[exact execution|split;[|exact coverage]]].
  exact(visits data(NestedPassFacts.alignment _ _ _ _ _ _ _ facts)).
Qed.
End Constructed.
End SourceConstructedPassForest.
Print Assumptions SourceConstructedPassForest.checked.
