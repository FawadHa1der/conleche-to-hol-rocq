(** A finite executable representation of the source workerView. All reads
    come from the actual frozen base and logical slot contents; no serial
    environment or agreement witness is used to construct this value. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import Syntax SourceIndex SourceIndexBelow SourceDeferredBase SourceDeferredView
 SourceViewMap SourceDeferredSupport.
Import ListNotations SourceDeferredBase SourceDeferredSupport.
Unset Implicit Arguments.
Module SourceWorkerView.
Definition make hash B slots v:=SourceIndex.mkIndexed Env_empty
 (SourceViewMap.gather(indexed hash B slots v)(keys B))v[]
 (map snd(SourceViewMap.gather(findTable hash B slots v)(keys B))).
Theorem index hash B slots v n:
 SourceIndex.getIndex(SourceIndex.index(make hash B slots v))n=indexed hash B slots v n.
Proof.
 cbn[make SourceIndex.index];rewrite SourceViewMap.index_lookup;apply SourceViewMap.complete,indexed_support.
Qed.
Theorem below hash B slots v:SourceIndexBelow.Below(make hash B slots v).
Proof.
 split;[reflexivity|].
 intros n c ci Found;rewrite index in Found;exact(indexed_below hash B slots v n c ci Found).
Qed.
Theorem find hash B slots v n:SourceIndex.find(make hash B slots v)n=SourceDeferredBase.find hash B slots v n.
Proof.
 change((match SourceIndex.getIndex(SourceIndex.index(make hash B slots v))n with
 |Some(c,ci)=>if c<?v then Some ci else None|None=>None end)=SourceDeferredBase.find hash B slots v n).
 rewrite index,<-(indexed_find hash B slots v n).
 destruct(indexed hash B slots v n)as[[c ci]|]eqn:Found;[|reflexivity].
 assert(Inside:(c<?v)=true)by(apply Nat.ltb_lt;exact(indexed_below hash B slots v n c ci Found)).
 rewrite Inside;reflexivity.
Qed.
Theorem raw hash B slots v n:SourceIndex.rawTable(make hash B slots v)n=findTable hash B slots v n.
Proof.
 unfold SourceIndex.rawTable;cbn[make SourceIndex.tableIndex].
 rewrite(SourceViewMap.table_lookup(keys B)(findTable hash B slots v)(table_name hash B slots v)).
 apply SourceViewMap.complete,table_support.
Qed.
Theorem table hash B slots v n:SourceIndex.findTable(make hash B slots v)n=SourceDeferredView.workerTable hash B slots v n.
Proof.
 unfold SourceIndex.findTable,SourceDeferredView.workerTable;rewrite find,raw;reflexivity.
Qed.
Theorem agrees hash B slots fe:SourceDeferredView.Agrees hash B slots fe->
 (forall n,SourceIndex.find(make hash B slots(SourceIndex.visibleBelow fe))n=SourceIndex.find fe n)/\
 (forall n,SourceIndex.rawTable(make hash B slots(SourceIndex.visibleBelow fe))n=SourceIndex.rawTable fe n)/\
 (forall n,SourceIndex.findTable(make hash B slots(SourceIndex.visibleBelow fe))n=SourceIndex.findTable fe n).
Proof.
 intro Agreement;split;[intro n;rewrite find;exact(SourceDeferredView.constants _ _ _ _ Agreement n)|split].
 - intro n;rewrite raw;exact(SourceDeferredView.raw _ _ _ _ Agreement n).
 - intro n;rewrite table;exact(SourceDeferredView.gated _ _ _ _ Agreement n).
Qed.
End SourceWorkerView.
Print Assumptions SourceWorkerView.below.
Print Assumptions SourceWorkerView.agrees.
