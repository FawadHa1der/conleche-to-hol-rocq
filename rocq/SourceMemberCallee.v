(** A read-back own-member name fixes node zero and the exact mutual
    component of the returned callee row. Its generated parameter split
    is the accepted root parameter list. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  SourceRecursorWitness SourceReturnedClassRows SourceReturnedClassCoverage SourceReturnedOwnMetadata
  SourceTargetClasses SourceCallTargetMetadata.
Unset Implicit Arguments.
Module SourceMemberCallee.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Theorem checked:forall ops envI envC p params ctors rd initial nested table cvs block out g prefix gens,
  checkBlockClasses ops envI p params ctors=ret(rd,initial)->
  SourceRecursorWitness.Facts ops envC p nested params table rd initial cvs block out g prefix gens->
  forall ctx,ctxNames ctx=InductiveBlocks.memberNames p->NoDup(ctxNames ctx)->
  ctxNumParams ctx=InductiveBlocks.bs_nP p->length params=ctxNumParams ctx->
  forall c m ns,c<length out->m<length(ctxNames ctx)->
  majorInd(SourceTargetClasses.major out c)=nth m(ctxNames ctx)NAnon->
  majorMember(SourceTargetClasses.major out c)=Some m /\InductiveBlocks.recTgtAt p c=m /\
  majorNumParams(SourceTargetClasses.major out c)=ctxNumParams ctx /\
  majorArgs(SourceTargetClasses.major out c)=params /\
  SourceReturnedClassCoverage.Related ops envI envC p(map cv_type cvs)ctx out ns c 0.
Proof.
  intros ops envI envC p params ctors rd initial nested table cvs block out g prefix gens classes facts
    ctx names unique parameters parameterCount c m ns bound member named.
  destruct(SourceReturnedClassRows.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes facts c bound)
    as[target[targetBound[reading[majorAt[inClass targetMember]]]]].
  destruct(SourceCallTargetMetadata.member ops envI envC p params ctors rd initial(map cv_type cvs)table(genClasses g)
    classes(SourceRecursorWitness.normals _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
    ctx(SourceTargetClasses.major out c)m names unique parameters parameterCount inClass member named)
    as[own[count[args size]]].
  split;[exact own|split;[rewrite own in targetMember;exact targetMember|split;[exact count|split;[exact args|]]]].
  left;split;[reflexivity|exists m;exact own].
Qed.
End SourceMemberCallee.
Print Assumptions SourceMemberCallee.checked.
