(** Every node in the actual flattened positivity forest retains its
    exact constructor records. A constructor selected from one of that
    node's members therefore has a real telescope visit in the same table. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall BlockPositivity NestedPosDeriv NestedPosRecords
  SourcePosTree SourceNodeRuns NestedGroupConstructorFacts NestedConstructorVisit NestedVisitOrder NestedTelescopeLengths.
Import ListNotations.
Unset Implicit Arguments.
Module NestedNodeRecords.
Import BlockInstallation BlockPositivity NestedPositivity.
Theorem tree:forall ops env ctx table trees,NestedPosRecords.TreeRec ops env ctx table trees->
  forall t,In t(SourcePosTree.forest trees)->
  NestedPosRecords.FrameRec ops env ctx table(SourcePosTree.ancestor t)(keyLevels(SourcePosTree.key t))
    (keyArgs(SourcePosTree.key t))(SourcePosTree.group t).
Proof.
  intros ops env ctx table trees recorded;induction recorded;intros t inside;[contradiction|].
  change(In t(node occ anc key grp kids::(SourcePosTree.forest kids++SourcePosTree.forest rest)))in inside.
  destruct inside as[<-|inside];[exact H|apply in_app_iff in inside as[inside|inside];[exact(IHrecorded1 t inside)|exact(IHrecorded2 t inside)]].
Qed.
Theorem frame_parts:forall ops env ctx prog us ds grp trees,
  PosD ops env ctx(frame prog us ds grp)trees->exists cs,groupCtors ctx(length ds)(map fst grp)=Some cs /\
    PosD ops env ctx(ctors(rev(grpNews us ds(hiAt ctx(length prog))grp)++prog)
      (hiAt ctx(length prog)+length grp)us ds(map fst grp)(grpHoles(hiAt ctx(length prog))grp)cs)trees.
Proof. intros ops env ctx prog us ds grp trees run;inversion run;subst;exists cs;split;assumption. Qed.
Theorem constructor:forall ops env ctx table prog us ds grp trees,
  PosD ops env ctx(frame prog us ds grp)trees->NestedPosRecords.FrameRec ops env ctx table prog us ds grp->
  forall name np cs cv nf,In name(map fst grp)->nestContainer ctx name=Some(np,cs)->In(cv,nf)cs->
  exists crest kinds fields res visits,
    nestCrest(map fst grp)us ds(grpHoles(hiAt ctx(length prog))grp)
      (instantiateLevels(cv_lparams cv)us(cv_type cv))=Some crest /\
    PosD ops env ctx(tele(rev(grpNews us ds(hiAt ctx(length prog))grp)++prog)
      (hiAt ctx(length prog)+length grp)nf 0 crest kinds fields res)visits /\
    length fields=nf /\length kinds=nf /\
    In(nestCtorNf ctx(rev(grpNews us ds(hiAt ctx(length prog))grp)++prog)
      (hiAt ctx(length prog)+length grp)us ds cv fields res)table /\NestedVisitOrder.Included visits trees /\
    forall i,i<nf->exists nd input kind sub,
      nth_error fields i=Some nd /\nth_error kinds i=Some kind /\
      PosD ops env ctx(field(rev(grpNews us ds(hiAt ctx(length prog))grp)++prog)
        (hiAt ctx(length prog)+length grp+i)0 input kind nd)sub.
Proof.
  intros ops env ctx table prog us ds grp trees deriv recorded name np cs cv nf named container member.
  destruct(frame_parts _ _ _ _ _ _ _ _ deriv)as[all[collected walked]].
  destruct(proj2(NestedGroupConstructorFacts.specification _ _ _ _ collected)name named)
    as[params[entries[found[count included]]]].
  rewrite container in found;inversion found;subst params entries.
  destruct(NestedVisitOrder.constructor ops env ctx _ _ walked cv nf(included(cv,nf)member))
    as[crest[kinds[fields[res[visits[crestRun[visit subforest]]]]]]].
  pose proof(NestedTelescopeLengths.lengths ops env ctx _ _ visit)as[countKinds countFields].
  exists crest,kinds,fields,res,visits;split;[exact crestRun|split;[exact visit|split;[exact countFields|split;[exact countKinds|split]]]].
  - exact(recorded all collected(cv,nf)(included(cv,nf)member)crest kinds fields res visits crestRun visit).
  - split;[exact subforest|].
    intros i bound;destruct(nth_error fields i)as[nd|]eqn:selected.
    + destruct(NestedVisitOrder.field ops env ctx _ _ visit i nd selected)as[input[tag[sub[kindFound[walkField within]]]]].
      exists nd,input,tag,sub;split;[reflexivity|split;[exact kindFound|]].
      rewrite Nat.add_0_r in walkField;exact walkField.
    + apply nth_error_None in selected;lia.
Qed.
Theorem reached:forall ops env ctx table trees,
  NestedPosRecords.TreeRec ops env ctx table trees->forall t,In t(SourcePosTree.forest trees)->
  SourceNodeRuns.Runs ops env ctx t->forall name np cs cv nf,
  In name(map fst(SourcePosTree.group t))->nestContainer ctx name=Some(np,cs)->In(cv,nf)cs->
  exists crest kinds fields res visits,
    let prog:=SourcePosTree.ancestor t in let us:=keyLevels(SourcePosTree.key t)in
    let ds:=keyArgs(SourcePosTree.key t)in let grp:=SourcePosTree.group t in
    nestCrest(map fst grp)us ds(grpHoles(hiAt ctx(length prog))grp)
      (instantiateLevels(cv_lparams cv)us(cv_type cv))=Some crest /\
    PosD ops env ctx(tele(rev(grpNews us ds(hiAt ctx(length prog))grp)++prog)
      (hiAt ctx(length prog)+length grp)nf 0 crest kinds fields res)visits /\
    length fields=nf /\length kinds=nf /\
    In(nestCtorNf ctx(rev(grpNews us ds(hiAt ctx(length prog))grp)++prog)
      (hiAt ctx(length prog)+length grp)us ds cv fields res)table /\NestedVisitOrder.Included visits(SourcePosTree.children t) /\
    forall i,i<nf->exists nd input kind sub,
      nth_error fields i=Some nd /\nth_error kinds i=Some kind /\
      PosD ops env ctx(field(rev(grpNews us ds(hiAt ctx(length prog))grp)++prog)
        (hiAt ctx(length prog)+length grp+i)0 input kind nd)sub.
Proof.
  intros ops env ctx table trees recorded t inside run name np cs cv nf named container member.
  exact(constructor ops env ctx table _ _ _ _ _ (proj1 run)(tree ops env ctx table trees recorded t inside)name np cs cv nf named container member).
Qed.
End NestedNodeRecords.
Print Assumptions NestedNodeRecords.reached.
