(** An actual frame-hole call fixes its existing owner as the related
    callee. Prefix read-back and mutual-member separation are recovered
    from that same executed node, including cached ancestor stacks. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  StoredLfpDatum StoredContainerCoverage StoredFormerSyntax StoredConstructorReading
  SourceRecursorWitness SourceReturnedClassRows SourceReturnedClassCoverage SourceTargetClasses
  SourcePosTree SourceNodeRuns SourceNodeOwners SourceNodeMatch SourceCheckedAncestorMatch SourceNodeExternalNames.
Unset Implicit Arguments.
Module SourceAncestorCallee.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Section Ancestor.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variables(envI:Env)(ctx:NestCtx)(cval:Name->(Name->nat)->V)(own:StoredLfpDatum.Data V)
  (presentations:StoredContainerCoverage.Presentations C M H cval).
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H cval presentations).
Hypothesis cover:StoredContainerCoverage.Cover envI ctx blocks.
Hypothesis syntax:forall datum,In datum blocks->StoredFormerSyntax.Holds envI cval datum.
Hypothesis readings:forall datum,In datum blocks->StoredConstructorReading.Holds C M H datum envI.
Hypothesis separated:forall n cv caps,ctxFind ctx n=Some(CIInd cv caps)->Name_mem n(ctxNames ctx)=false->n<>quotName->
  Forall(fun c=>Name_mem c(ctxNames ctx)=false)(caps_all caps).
Theorem checked:forall ops envC p params ctors rd initial nested table cvs block out g prefix gens,
  checkBlockClasses ops envI p params ctors=ret(rd,initial)->
  SourceRecursorWitness.Facts ops envC p nested params table rd initial cvs block out g prefix gens->
  ctxNames ctx=InductiveBlocks.memberNames p->forall c,c<length out->
  forall ns b prog v h,0<b->b<=length ns->
  let t:=SourceNodeOwners.entry ns b in
  SourceNodeRuns.Runs ops envI ctx t->In h(SourceNodeOwners.group ctx t)->
  nth_error(rev prog)v=Some h->(exists middle,skipn(length prog-v)prog=middle++SourcePosTree.ancestor t)->
  majorInd(SourceTargetClasses.major out c)=keyName(holeKey h)->forall suffix,
  let pre:=map(replaceFVars(nestHoleImg ctx(skipn(length prog-v)prog)))(keyArgs(holeKey h))in
  targetClassMatch ops envC p(map cv_type cvs)
    (majorOpeners(SourceTargetClasses.major out c))(majorLevels(SourceTargetClasses.major out c))
    (majorArgs(SourceTargetClasses.major out c))(keyLevels(holeKey h))
    (firstn(majorNumParams(SourceTargetClasses.major out c))(pre++suffix))=ret true->
  majorMember(SourceTargetClasses.major out c)=None /\
  majorNumParams(SourceTargetClasses.major out c)=length pre /\
  SourceReturnedClassCoverage.Related ops envI envC p(map cv_type cvs)ctx out ns c b.
Proof.
  intros ops envC p params ctors rd initial nested table cvs block out g prefix gens classes facts names
    c bound ns b prog v h positive bounded t run member selected suffixExists named suffix pre matcher.
  destruct(SourceReturnedClassRows.checked ops envI envC p params ctors rd initial nested table cvs block out g prefix gens classes facts c bound)
    as[target[targetBound[reading[majorAt[inClass targetMember]]]]].
  destruct(SourceCheckedAncestorMatch.hole_prefix ops envI ctx t prog v h run member selected suffixExists)
    as[inGroup[levels[prefixEq[extra stack]]]].
  assert(external:Name_mem(majorInd(SourceTargetClasses.major out c))(ctxNames ctx)=false).
  { rewrite named;exact(SourceNodeExternalNames.group ctx separated ops envI t run h member). }
  destruct(SourceCheckedAncestorMatch.checked C M H envI ctx cval own presentations cover syntax readings
    ops envC p params ctors rd initial(map cv_type cvs)table(genClasses g)classes
    (SourceRecursorWitness.normals _ _ _ _ _ _ _ _ _ _ _ _ _ _ facts)
    (SourceTargetClasses.major out c)names inClass external ops t prog extra(keyLevels(holeKey h))pre suffix
    run ltac:(rewrite named;exact inGroup)levels stack prefixEq matcher)
    as[outside[count matched]].
  split;[exact outside|split;[exact count|right;split;[exact positive|split;[exact bounded|exact(conj run matched)]]]].
Qed.
End Ancestor.
End SourceAncestorCallee.
Print Assumptions SourceAncestorCallee.checked.
