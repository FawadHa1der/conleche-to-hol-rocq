(** A generated container leaf determines its outside class and exact
    parameter split from the executed class checker. The selected node
    then matches using the actual later-environment parameter comparison. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  BlockLookupCongruence SourceCallTargetMetadata SourceOutsideClassMetadata SourceGeneratedNodeMatch
  SourcePosTree SourceNodeRuns SourceNodeMatch RestoredTelescopeSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCheckedContainerMatch.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Theorem checked:forall ops env0 envC p params ctors rd initial tys table ms,
  checkBlockClasses ops env0 p params ctors=ret(rd,initial)->
  classesNfs ops envC p tys table initial=ret ms->
  forall ctx major,ctxNames ctx=InductiveBlocks.memberNames p->
  (forall n,ctxFind ctx n=Env_find env0 n)->In major ms->
  forall walkOps walkEnv t prog n us np cs args fvs i vs,
  SourceNodeRuns.Runs walkOps walkEnv ctx t->SourcePosTree.occurrence t=prog->
  SourcePosTree.key t=mkNestKey n us(firstn np args)->majorInd major=n->
  Name_mem n(ctxNames ctx)=false->nestContainer ctx n=Some(np,cs)->
  Forall(fun e=>fvarRange e<=hiAt ctx(length prog))(firstn np args)->
  let image:=RestoredTelescopeSyntax.imagesAfter
    (RestoredTelescopeSyntax.imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs))
    (hiAt ctx(length prog)+i)vs in
  targetClassMatch ops envC p tys(majorOpeners major)(majorLevels major)(majorArgs major)us
    (firstn(majorNumParams major)(map(replaceFVars image)args))=ret true->
  majorMember major=None /\majorNumParams major=np /\
    SourceNodeMatch.Matches ops envC p tys ctx major t.
Proof.
  intros ops env0 envC p params ctors rd initial tys table ms classes normals ctx major names lookup inside
    walkOps walkEnv t prog n us np cs args fvs i vs run occurrence key named external container scopes image matched.
  assert(outside:majorMember major=None).
  { exact(SourceCallTargetMetadata.outside ops env0 envC p params ctors rd initial tys table ms classes normals
      ctx major names inside ltac:(rewrite named;exact external)). }
  destruct(SourceOutsideClassMetadata.normalized ops env0 p params ctors rd initial envC tys table ms classes normals
    major inside outside)as[absent[nonquot[count recorded]]].
  pose proof(BlockLookupCongruence.container ctx(mkNestCtx[][]0[][]LZero(Env_find env0))lookup n)as same.
  change(nestContainer ctx n=targetCtorsOf env0 n)in same.
  rewrite <-named,recorded in same;rewrite named,container in same;injection same as parameterCount constructorRows.
  assert(npEqual:majorNumParams major=np)by(symmetry;exact parameterCount).
  split;[exact outside|split;[exact npEqual|]].
  exact(SourceGeneratedNodeMatch.container_at walkOps walkEnv ops envC p tys ctx t prog major n us np args fvs i vs
    run occurrence key outside named npEqual scopes matched).
Qed.
End SourceCheckedContainerMatch.
Print Assumptions SourceCheckedContainerMatch.checked.
