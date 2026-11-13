(** Own-class coordinates and data for the same concrete constructor
    Result used by the nested model. Metadata, uniqueness and bounds
    are recovered from its accepted run and generated recursor facts. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail CoreKnot BlockHoleFacts
  NestedConstructorConstruction NestedPassFacts NestedStageReadings NestedStoredDatum NestedContextReindex
  StoredLfpDatum SourceRecursorWitness SourceReturnedClassCoverage SourceReturnedOwnMetadata
  ClassOwnMetadata SourceTargetClasses SourceCanonicalClasses SourceOwnClassData SourcePosTree SourceNodeAdmissible.
Unset Implicit Arguments.
Module SourceConstructedOwnClass.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck UniformBlockInstall.
Section Constructed.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Let ST:SetTheory V:=fromCore C M H.
Local Existing Instance ST.
Variables(env:Env)(old:EnvModel env)(mode:CheckMode)(fuel:nat)(decl:list ConstantInfo)
  (raw:InductiveBlocks.BlockShape)(q:BlockPass)(final:Env)
  (result:NestedConstructorConstruction.Result C M H env old mode fuel decl raw q final).
Local Abbreviation original:=(NestedConstructorConstruction.context C M H env old mode fuel decl raw q final result).
Local Abbreviation holes:=(NestedConstructorConstruction.holes C M H env old mode fuel decl raw q final result).
Local Abbreviation middle:=(NestedConstructorConstruction.middle C M H env old mode fuel decl raw q final result).
Local Abbreviation envC:=(InductiveBlocks.consBlockCtors(ctxNumParams original)(passCtors q)(passEnv q)).
Local Abbreviation ctx:=(NestedContextReindex.withFind original(Env_find envC)).
Local Abbreviation own:=(NestedStoredDatum.datum C M H env old mode fuel decl raw q final result).
Local Abbreviation cval:=(em_cval middle).
Local Abbreviation p:=(passShape q).
Theorem checked:forall blocks ns nested block out g pre gens,
  SourceRecursorWitness.Facts(CoreKnot.opsAt mode fuel)envC p nested(passParams q)(passTable q)
    (passReading q)(passClasses q)(passFormers q)block out g pre gens->
  forall phi base xs c m,c<length out->majorMember(SourceTargetClasses.major out c)=Some m->
  SourceCanonicalClasses.guard C M H own cval envC p out phi base xs c->
  let frame:=SourceNodeAdmissible.frame C M H cval envC ctx ns phi base xs 0 in
  m<StoredLfpDatum.members own /\
  SourceNodeAdmissible.component envC own blocks ns 0(majorInd(SourceTargetClasses.major out c))=m /\
  SourceCanonicalClasses.indices C M H own blocks cval envC p out phi base xs c=
    StoredLfpDatum.indices C M H own phi frame m /\
  SourceCanonicalClasses.carrier C M H own blocks cval envC p out phi base xs c=
    StoredLfpDatum.carrier C M H own phi frame m /\
  (forall j fs,SourceCanonicalClasses.injection own blocks envC p out phi c j fs=StoredLfpDatum.injection own phi m j fs) /\
  (forall t j fs,SourceCanonicalClasses.fitted C M H own blocks cval envC p out phi base xs c t j fs<->
    StoredLfpDatum.Fits C M H own phi frame(StoredLfpDatum.carrier C M H own phi frame)t m j fs).
Proof.
  intros blocks ns nested block out g pre gens recursors phi base xs c m bound ownMajor guard frame.
  pose proof(NestedConstructorConstruction.source C M H env old mode fuel decl raw q final result)as passFacts.
  pose proof(NestedPassFacts.context _ _ _ _ _ _ _ passFacts)as contextRun.
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ contextRun)as[names[levels[params more]]].
  pose proof(SourceReturnedClassCoverage.class_run _ _ _ _ _
    (NestedConstructorConstruction.pass C M H env old mode fuel decl raw q final result))as classes.
  destruct(SourceReturnedOwnMetadata.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes recursors c m bound ownMajor)
    as[memberBound[target metadata]].
  assert(named:majorInd(SourceTargetClasses.major out c)=StoredLfpDatum.member own m).
  { change(majorInd(SourceTargetClasses.major out c)=nth m(ctxNames original)NAnon).
    rewrite names;exact(proj1(metadata m ownMajor)). }
  assert(unique:NoDup(StoredLfpDatum.names own)).
  { change(NoDup(ctxNames original));exact(NestedStageReadings.names_unique C M H env old mode fuel decl raw q final result). }
  assert(member:m<StoredLfpDatum.members own).
  { change(m<length(ctxNames original));rewrite names;unfold InductiveBlocks.memberNames;rewrite length_map;exact memberBound. }
  split;[exact member|].
  exact(SourceOwnClassData.checked C M H own blocks cval envC ctx ns p out phi base xs c m
    ownMajor target named unique eq_refl member params guard).
Qed.
End Constructed.
End SourceConstructedOwnClass.
Print Assumptions SourceConstructedOwnClass.checked.
