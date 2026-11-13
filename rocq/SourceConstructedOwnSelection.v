(** Actual own-class selection supplies the named declaration and exact
    raw former telescope, including every parameter and index count. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax Denotes Semantics
  BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck BlockTail CoreKnot BlockHoleFacts
  NestedConstructorConstruction NestedPassFacts NestedStageReadings NestedStoredDatum NestedContextReindex
  StoredLfpDatum NestedStoredMetadata AcceptedFormerDomains ClassOwnMetadata SourceReturnedClassRows SourcePassContextParameters SourceRecursorWitness SourceReturnedClassCoverage SourceReturnedOwnMetadata
  ClassOwnMetadata SourceTargetClasses SourceCanonicalClasses SourceOwnClassData SourcePosTree SourceNodeAdmissible.
Unset Implicit Arguments.
Module SourceConstructedOwnSelection.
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
Theorem checked:forall nested block out g pre gens,
  SourceRecursorWitness.Facts(CoreKnot.opsAt mode fuel)envC p nested(passParams q)(passTable q)
    (passReading q)(passClasses q)(passFormers q)block out g pre gens->
  forall c k,c<length out->majorMember(SourceTargetClasses.major out c)=Some k->
  exists target cv caps,
    nth_error(readClasses(passReading q))c=Some target /\
    SourceTargetClasses.major out c=nth target(genClasses g)defaultMajor /\
    InductiveBlocks.recTgtAt p c=k /\
    k<StoredLfpDatum.members own /\
    Env_find envC(StoredLfpDatum.member own k)=Some(CIInd cv caps) /\
    StoredLfpDatum.member own k=majorInd(SourceTargetClasses.major out c) /\
    majorLevels(SourceTargetClasses.major out c)=map LParam(InductiveBlocks.blockLps p) /\
    majorArgs(SourceTargetClasses.major out c)=passParams q /\
    (forall psi,length(majorArgs(SourceTargetClasses.major out c))=length(StoredLfpDatum.params own psi)) /\
    (forall psi,majorNumIndices(SourceTargetClasses.major out c)=length(StoredLfpDatum.indexFields own k psi)) /\
    nth target(genFormerTys g)defaultExpr=cv_type cv /\
    nth_error(passFormers q)k=Some cv.
Proof.
  intros nested block out g pre gens facts c k bound ownMajor.
  pose proof(NestedConstructorConstruction.source C M H env old mode fuel decl raw q final result)as source.
  pose proof(NestedPassFacts.context _ _ _ _ _ _ _ source)as context.
  pose proof(NestedConstructorConstruction.pass C M H env old mode fuel decl raw q final result)as passed.
  pose proof(SourceReturnedClassCoverage.class_run _ _ _ _ _ passed)as classes.
  destruct(SourceReturnedClassRows.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes facts c bound)
    as[target[targetBound[reading[major[inClass memberTarget]]]]].
  destruct(SourceReturnedOwnMetadata.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes facts c k bound ownMajor)
    as[memberBound[memberAt metadata]].
  destruct(metadata k ownMajor)as[name[levels[arguments[count[indices rest]]]]].
  destruct(BlockHoleFacts.blockNestCtx_shapes _ _ _ _ _ context)as[names[lps[np[len more]]]].
  assert(member:k<StoredLfpDatum.members own).
  { change(k<length(ctxNames original));rewrite names;unfold InductiveBlocks.memberNames;rewrite length_map;exact memberBound. }
  set(cv:=nth k(passFormers q)InductiveBlocks.defaultCV).
  pose proof(NestedStoredMetadata.member_at C M H env old mode fuel decl raw q final result k member)as selected.
  pose proof(NestedStoredMetadata.member_lookup C M H env old mode fuel decl raw q final result k member)as found.
  assert(params:passParams q=ctxParams original)by(exact(SourcePassContextParameters.checked _ _ _ _ _ _ _ passed context)).
  assert(parameterCount:length(passParams q)=InductiveBlocks.bs_nP p)by(rewrite params,len,np;reflexivity).
  assert(args:majorArgs(SourceTargetClasses.major out c)=passParams q).
  { rewrite arguments,<-parameterCount,firstn_all;reflexivity. }
  pose proof(SourceRecursorWitness.normals _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)as normals.
  pose proof(ClassOwnMetadata.classesNfs_own _ _ _ _ _ _ _ _ _
    (ClassOwnMetadata.checked_own _ _ _ _ _ _ _ classes)normals)as ownMetadata.
  rewrite params in ownMetadata.
  destruct(AcceptedFormerDomains.own_telescope _ _ _ _ _ _ _(NestedPassFacts.formers _ _ _ _ _ _ _ source)
    _ _ _ context _ _(ownMetadata)target k cv ltac:(rewrite <-major;exact ownMajor)selected)
    as[sort[free[closed[indexCount teles]]]].
  exists target,cv,(InductiveBlocks.blockCapsAt p k(InductiveBlocks.blockRawRec raw)).
  split;[exact reading|split;[exact major|split;[exact memberAt|split;[exact member|split;[exact found|split]]]]].
  - change(nth k(ctxNames original)NAnon=majorInd(SourceTargetClasses.major out c));rewrite names;exact(eq_sym name).
  - split;[exact levels|split;[exact args|split]].
    + intro psi;rewrite args,parameterCount,(NestedStoredDatum.parameters C M H env old mode fuel decl raw q final result psi),np;reflexivity.
    + split.
      * intro psi;rewrite major;exact indexCount.
      * split;[|exact selected].
        exact(AcceptedFormerDomains.own_type _ _ _ _(SourceRecursorWitness.formers _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
          target k cv ltac:(rewrite <-major;exact ownMajor)selected).
Qed.
End Constructed.
End SourceConstructedOwnSelection.
Print Assumptions SourceConstructedOwnSelection.checked.
