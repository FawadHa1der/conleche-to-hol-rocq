(** A named recursive leaf fixes a real returned-class callee position
    before candidate valuations are introduced. Its checked matcher and
    its actual descendant position supply class relatedness and depth. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  SourceRecursorWitness SourceReturnedClassRows SourceReturnedClassCoverage SourceTargetClasses
  SourcePosTree SourceNodeRuns SourceNodeOwners SourceNodeMatch SourceCheckedContainerMatch
  RestoredTelescopeSyntax SourceVisitDepth.
Import ListNotations.
Unset Implicit Arguments.
Module SourceContainerCallee.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Theorem checked:forall ops envI envC p params ctors rd initial nested table cvs block out g prefix gens,
  checkBlockClasses ops envI p params ctors=ret(rd,initial)->
  SourceRecursorWitness.Facts ops envC p nested params table rd initial cvs block out g prefix gens->
  forall ctx,ctxNames ctx=InductiveBlocks.memberNames p->(forall n,ctxFind ctx n=Env_find envI n)->
  forall c,c<length out->forall ns t,In t ns->SourceNodeRuns.Runs ops envI ctx t->
  forall prog n us np cs args fvs i vs,
  SourcePosTree.occurrence t=prog->SourcePosTree.key t=mkNestKey n us(firstn np args)->
  majorInd(SourceTargetClasses.major out c)=n->Name_mem n(ctxNames ctx)=false->nestContainer ctx n=Some(np,cs)->
  Forall(fun e=>fvarRange e<=hiAt ctx(length prog))(firstn np args)->
  let major:=SourceTargetClasses.major out c in
  let image:=RestoredTelescopeSyntax.imagesAfter
    (RestoredTelescopeSyntax.imagesAfter(nestHoleImg ctx prog)(hiAt ctx(length prog))(firstn i fvs))
    (hiAt ctx(length prog)+i)vs in
  targetClassMatch ops envC p(map cv_type cvs)(majorOpeners major)(majorLevels major)(majorArgs major)us
    (firstn(majorNumParams major)(map(replaceFVars image)args))=ret true->
  exists b,0<b /\b<=length ns /\SourceNodeOwners.entry ns b=t /\
    majorMember major=None /\majorNumParams major=np /\
    SourceReturnedClassCoverage.Related ops envI envC p(map cv_type cvs)ctx out ns c b /\
    forall caller,caller<S(length ns)->
    (caller=0 \/In t(SourcePosTree.forest(SourcePosTree.children(SourceNodeOwners.entry ns caller))))->
    SourcePosTree.depth ns caller<SourcePosTree.depth ns b.
Proof.
  intros ops envI envC p params ctors rd initial nested table cvs block out g prefix gens classes facts
    ctx names lookup c bound ns t inside run prog n us np cs args fvs i vs occurrence key named external container scopes major image matcher.
  destruct(SourceReturnedClassRows.checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ classes facts c bound)
    as[target[targetBound[reading[majorAt[inClass member]]]]].
  destruct(SourceCheckedContainerMatch.checked ops envI envC p params ctors rd initial(map cv_type cvs)table(genClasses g)
    classes(SourceRecursorWitness.normals _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)ctx major names lookup inClass
    ops envI t prog n us np cs args fvs i vs run occurrence key named external container scopes matcher)
    as[outside[parameterCount matched]].
  destruct(SourceVisitDepth.selected ns t inside)as[b[positive[bounded entry]]].
  exists b;split;[exact positive|split;[exact bounded|split;[exact entry|split;[exact outside|split;[exact parameterCount|split]]]]].
  - right;split;[exact positive|split;[exact bounded|rewrite entry;exact(conj run matched)]].
  - intros caller callerBound visited;apply(SourceVisitDepth.deeper ns caller b callerBound positive bounded).
    rewrite entry;exact visited.
Qed.
End SourceContainerCallee.
Print Assumptions SourceContainerCallee.checked.
