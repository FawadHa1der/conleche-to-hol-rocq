(** Loop postconditions expose the actual write effect and control state.
    Each append retains all old allocated words, not merely the new segment. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInductiveWorkCode AguaLFrontInductiveIdsRead.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame AguaLFrontInductiveWorkCode AguaLFrontInductiveIdsRead.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveIdsPost.
Definition IndIdsAppend m final value:=WorkReady final 71/\WordStoreFrame[71]%nat m final/\
 exists fresh,U fresh=U(readWord m(tier0 71)(W 0))+1/\
 U(readWord final(tier0 71)(W 0))=U fresh/\readWord final(tier0 71)fresh=value/\
 WorkPrefix m final 71(readWord m(tier0 71)(W 0)).
Definition IndIdsResult s signal final next:=match next with
 |IndIdsDone=>signal=Returned[locals s 2;locals s 3]/\heap final=heap s
 |IndIdsSkip cursor=>signal=Normal/\heap final=heap s/\locals final 1=cursor/\locals final 3=locals s 3
 |IndIdsEmit cursor value=>signal=Normal/\locals final 1=cursor/\locals final 3=add(locals s 3)(W 1)/\IndIdsAppend(heap s)(heap final)value end.
Definition IndIdsKeep s final:=locals final 2=locals s 2.
End AguaLFrontInductiveIdsPost.
