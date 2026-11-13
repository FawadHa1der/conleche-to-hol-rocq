(** Actual own-class constructor counts agree with the same retained
    datum used by the constructed model, including empty members. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail CoreKnot
  NestedConstructorConstruction NestedPassFacts NestedRootData NestedDataRows ClassOwnMetadata
  SourceRecursorWitness SourceReturnedOwnMetadata SourceReturnedClassCoverage SourceTargetClasses
  SourceReturnedConstructorExecution GeneratedCallData NestedStoredDatum NestedStoredMetadata StoredLfpDatum BlockHoleFacts.
Import ListNotations.
Unset Implicit Arguments.
Module SourceConstructedOwnEntries.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall.
Section Constructed.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel:nat)(decl:list ConstantInfo)
  (raw:InductiveBlocks.BlockShape)(q:BlockPass)(final:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q final).
Local Abbreviation ctx:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q final result).
Local Abbreviation data:=(NestedConstructorConstruction.data C M H env old mode fuel decl raw q final result).
Local Abbreviation envC:=(InductiveBlocks.consBlockCtors(ctxNumParams ctx)(passCtors q)(passEnv q)).
Local Abbreviation ops:=(CoreKnot.opsAt mode fuel).
Local Abbreviation datum:=(NestedStoredDatum.datum C M H env old mode fuel decl raw q final result).
Theorem checked:forall nested block out g pre gens,
  SourceRecursorWitness.Facts ops envC(passShape q)nested(passParams q)(passTable q)
    (passReading q)(passClasses q)(passFormers q)block out g pre gens->
  forall c m,c<length out->majorMember(SourceTargetClasses.major out c)=Some m->
  length(majorCtors(SourceTargetClasses.major out c))=StoredLfpDatum.constructorCount datum m.
Proof.
  intros nested block out g pre gens recursors c m bound own.
  pose proof(NestedConstructorConstruction.source C M H env old mode fuel decl raw q final result)as facts.
  pose proof(SourceReturnedClassCoverage.class_run _ _ _ _ _
    (NestedConstructorConstruction.pass C M H env old mode fuel decl raw q final result))as classes.
  destruct(SourceReturnedOwnMetadata.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes recursors c m bound own)
    as[member[target metadata]].
  destruct(metadata m own)as[named[levels[args[np[indices[constructors openers]]]]]].
  rewrite constructors.
  assert(mbound:m<StoredLfpDatum.members datum).
  { change(m<length(ctxNames ctx)).
    rewrite(proj1(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _(NestedPassFacts.context _ _ _ _ _ _ _ facts))).
    unfold InductiveBlocks.memberNames;rewrite length_map;exact member. }
  pose proof(NestedStoredMetadata.row C M H env old mode fuel decl raw q final result m mbound)as row.
  rewrite(nth_error_nth _ _ [] row).
  exact(NestedStoredMetadata.row_count C M H env old mode fuel decl raw q final result _ _ row).
Qed.
End Constructed.
End SourceConstructedOwnEntries.
Print Assumptions SourceConstructedOwnEntries.checked.
