(** An ancestor call's parameter prefix is fixed by executed class and
    node metadata, including constructor-free mutual members. Its actual
    generated matcher therefore identifies the owner node's class. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  StoredLfpDatum StoredContainerCoverage StoredFormerSyntax StoredConstructorReading
  BlockLookupCongruence SourceCallTargetMetadata SourceOutsideClassMetadata SourceGeneratedNodeMatch SourceNodeParameterCount
  NestedPosDeriv SourcePosTree SourceNodeRuns SourceNodeMatch SourceNodeOwners SourceNodeStackSuffix SourceCallNodeMatch.
Import ListNotations.
Unset Implicit Arguments.
Module SourceCheckedAncestorMatch.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Theorem hole_prefix:forall ops env ctx t prog i h,
  SourceNodeRuns.Runs ops env ctx t->In h(SourceNodeOwners.group ctx t)->
  nth_error(rev prog)i=Some h->
  (exists middle,skipn(length prog-i)prog=middle++SourcePosTree.ancestor t)->
  In(keyName(holeKey h))(map fst(SourcePosTree.group t)) /\
  keyLevels(holeKey h)=keyLevels(SourcePosTree.key t) /\
  map(replaceFVars(nestHoleImg ctx(skipn(length prog-i)prog)))(keyArgs(holeKey h))=
    map(replaceFVars(nestHoleImg ctx prog))(keyArgs(SourcePosTree.key t)) /\
  exists extra,prog=extra++SourcePosTree.ancestor t.
Proof.
  intros ops env ctx t prog i h run member found suffix.
  destruct(SourceNodeStackSuffix.before NestHole prog(SourcePosTree.ancestor t)i h found suffix)
    as[before[extra whole]].
  destruct suffix as[middle tail].
  unfold SourceNodeOwners.group,NestedPositivity.grpNews in member.
  apply in_map_iff in member as[p[<- inside]].
  cbn[holeKey keyName keyLevels keyArgs];split;[apply in_map;exact inside|split;[reflexivity|split]].
  - apply map_ext_in;intros e contained;rewrite tail,whole.
    rewrite(SourceCallNodeMatch.readback ops env ctx t run middle e contained),
      (SourceCallNodeMatch.readback ops env ctx t run extra e contained);reflexivity.
  - exists extra;exact whole.
Qed.
Section Matching.
Context{V:Type}(C:P.Ops V)(M:P.Meta V)(H:P.Laws C).
Variables(env0:Env)(ctx:NestCtx)(cval:Name->(Name->nat)->V)(own:StoredLfpDatum.Data V)
  (presentations:StoredContainerCoverage.Presentations C M H cval).
Local Abbreviation blocks:=(StoredContainerCoverage.blocks C M H cval presentations).
Hypothesis cover:StoredContainerCoverage.Cover env0 ctx blocks.
Hypothesis syntax:forall datum,In datum blocks->StoredFormerSyntax.Holds env0 cval datum.
Hypothesis readings:forall datum,In datum blocks->StoredConstructorReading.Holds C M H datum env0.
Theorem checked:forall ops envC p params ctors rd initial tys table ms,
  checkBlockClasses ops env0 p params ctors=ret(rd,initial)->
  classesNfs ops envC p tys table initial=ret ms->
  forall major,ctxNames ctx=InductiveBlocks.memberNames p->In major ms->
  Name_mem(majorInd major)(ctxNames ctx)=false->
  forall walkOps t prog extra us pre suffix,
  SourceNodeRuns.Runs walkOps env0 ctx t->In(majorInd major)(map fst(SourcePosTree.group t))->
  us=keyLevels(SourcePosTree.key t)->prog=extra++SourcePosTree.ancestor t->
  pre=map(replaceFVars(nestHoleImg ctx prog))(keyArgs(SourcePosTree.key t))->
  targetClassMatch ops envC p tys(majorOpeners major)(majorLevels major)(majorArgs major)us
    (firstn(majorNumParams major)(pre++suffix))=ret true->
  majorMember major=None /\majorNumParams major=length pre /\
    SourceNodeMatch.Matches ops envC p tys ctx major t.
Proof.
  intros ops envC p params ctors rd initial tys table ms classes normals major names inside external
    walkOps t prog extra us pre suffix run named levels stack prefix matched.
  pose proof(SourceCallTargetMetadata.outside ops env0 envC p params ctors rd initial tys table ms classes normals
    ctx major names inside external)as outside.
  destruct(SourceOutsideClassMetadata.normalized ops env0 p params ctors rd initial envC tys table ms classes normals
    major inside outside)as[absent[nonquot[count recorded]]].
  assert(container:nestContainer ctx(majorInd major)=Some(majorNumParams major,majorCtors major)).
  { rewrite(BlockLookupCongruence.container ctx(mkNestCtx[][]0[][]LZero(Env_find env0))
      (StoredContainerCoverage.find_matches env0 ctx blocks cover)(majorInd major));exact recorded. }
  pose proof(SourceNodeParameterCount.checked C M H env0 ctx cval own presentations cover syntax readings
    walkOps t run(majorInd major)(majorNumParams major)(majorCtors major)named container)as nodeCount.
  assert(paramCount:majorNumParams major=length pre)by(rewrite prefix,length_map;exact nodeCount).
  split;[exact outside|split;[exact paramCount|]].
  exact(SourceGeneratedNodeMatch.ancestor_at walkOps env0 ops envC p tys ctx t major prog extra us pre suffix
    run outside named levels stack prefix paramCount matched).
Qed.
End Matching.
End SourceCheckedAncestorMatch.
Print Assumptions SourceCheckedAncestorMatch.checked.
