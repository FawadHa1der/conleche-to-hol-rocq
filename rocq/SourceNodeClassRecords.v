(** Actual nested constructor visits survive the selected class filter.
    The recorded argument vector is exactly the node read-back vector,
    including cached nodes whose retained ancestor stack is empty. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax BlockInstall BlockPositivity BlockRecursor BlockRecCheck
  NestedPosDeriv NestedPosRecords SourcePosTree SourceNodeRuns SourceNodeReadback SourceNodeMatch SourceCallNodeMatch
  NestedVisitOrder NestedNodeRecords ClassTableSelection.
Import ListNotations.
Unset Implicit Arguments.
Module SourceNodeClassRecords.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck NestedPositivity.
Theorem matched:forall ops env envC p tys ctx t,SourceNodeRuns.Runs ops env ctx t->
  forall major,SourceNodeMatch.Matches ops envC p tys ctx major t->forall extra hi cv fields res,
  targetClassMatch ops envC p tys(majorOpeners major)(majorLevels major)(majorArgs major)
    (nfLevels(nestCtorNf ctx(extra++SourcePosTree.ancestor t)hi
      (keyLevels(SourcePosTree.key t))(keyArgs(SourcePosTree.key t))cv fields res))
    (nfArgs(nestCtorNf ctx(extra++SourcePosTree.ancestor t)hi
      (keyLevels(SourcePosTree.key t))(keyArgs(SourcePosTree.key t))cv fields res))=ret true.
Proof.
  intros ops env envC p tys ctx t run major[_[_ matchRun]]extra hi cv fields res.
  cbn[nestCtorNf nfLevels nfArgs].
  assert(args:map(replaceFVars(nestHoleImg ctx(extra++SourcePosTree.ancestor t)))(keyArgs(SourcePosTree.key t))=
    map(SourceNodeReadback.readback ctx(SourcePosTree.occurrence t))(keyArgs(SourcePosTree.key t))).
  { apply map_ext_in;intros e inside;exact(SourceCallNodeMatch.readback ops env ctx t run extra e inside). }
  rewrite args;exact matchRun.
Qed.
Theorem selected:forall ops env envC p tys ctx table ms out,
  classesNfs ops envC p tys table ms=ret out->forall major,In major out->forall t,
  SourceNodeRuns.Runs ops env ctx t->SourceNodeMatch.Matches ops envC p tys ctx major t->
  forall extra hi cv nf fields res,In(cv,nf)(majorCtors major)->
  In(nestCtorNf ctx(extra++SourcePosTree.ancestor t)hi
    (keyLevels(SourcePosTree.key t))(keyArgs(SourcePosTree.key t))cv fields res)table->
  In(nestCtorNf ctx(extra++SourcePosTree.ancestor t)hi
    (keyLevels(SourcePosTree.key t))(keyArgs(SourcePosTree.key t))cv fields res)(majorNfs major).
Proof.
  intros ops env envC p tys ctx table ms out classes major inside t run matchRun extra hi cv nf fields res ctor recorded.
  eapply(ClassTableSelection.checked ops envC p tys table ms out classes major inside);[exact recorded| |].
  - exists cv,nf;split;[exact ctor|reflexivity].
  - exact(matched ops env envC p tys ctx t run major matchRun extra hi cv fields res).
Qed.
Theorem visited:forall ops env envC p tys ctx table trees ms out,
  NestedPosRecords.TreeRec ops env ctx table trees->classesNfs ops envC p tys table ms=ret out->
  forall major,In major out->forall t,In t(SourcePosTree.forest trees)->
  SourceNodeRuns.Runs ops env ctx t->SourceNodeMatch.Matches ops envC p tys ctx major t->
  forall np cv nf,nestContainer ctx(majorInd major)=Some(np,majorCtors major)->In(cv,nf)(majorCtors major)->
  exists crest kinds fields res visits,
    let prog:=SourcePosTree.ancestor t in let us:=keyLevels(SourcePosTree.key t)in
    let ds:=keyArgs(SourcePosTree.key t)in let grp:=SourcePosTree.group t in
    nestCrest(map fst grp)us ds(grpHoles(hiAt ctx(length prog))grp)
      (instantiateLevels(cv_lparams cv)us(cv_type cv))=Some crest /\
    PosD ops env ctx(tele(rev(grpNews us ds(hiAt ctx(length prog))grp)++prog)
      (hiAt ctx(length prog)+length grp)nf 0 crest kinds fields res)visits /\
    length fields=nf /\length kinds=nf /\
    In(nestCtorNf ctx(rev(grpNews us ds(hiAt ctx(length prog))grp)++prog)
      (hiAt ctx(length prog)+length grp)us ds cv fields res)(majorNfs major) /\
    NestedVisitOrder.Included visits(SourcePosTree.children t).
Proof.
  intros ops env envC p tys ctx table trees ms out recorded classes major inside t reached run matchRun np cv nf container ctor.
  destruct(NestedNodeRecords.reached ops env ctx table trees recorded t reached run(majorInd major)np
    (majorCtors major)cv nf(proj1(proj2 matchRun))container ctor)
    as[crest[kinds[fields[res[visits[crestRun[teleRun[fieldCount[kindCount[inTable[inChildren eachField]]]]]]]]]]].
  exists crest,kinds,fields,res,visits;split;[exact crestRun|split;[exact teleRun|split;[exact fieldCount|split;[exact kindCount|split]]]].
  - exact(selected ops env envC p tys ctx table ms out classes major inside t run matchRun _ _ cv nf fields res ctor inTable).
  - exact inChildren.
Qed.
End SourceNodeClassRecords.
Print Assumptions SourceNodeClassRecords.visited.
