(** Exact local bounds of nextReady's existing-block and fresh-claim
    branches, including the saturated claim whose lo becomes n+1. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceTypedRefProtocol SourceSchedulerCursorCalls
 SourceSchedulerLocalCursor SourceSchedulerBlockOwnership.
Import ListNotations.
Unset Implicit Arguments.
Module SourceSchedulerCursorBranches.
Module P:=SourceTypedRefProtocol.
Module C:=SourceSchedulerCursorCalls.
Module W:=SourceSchedulerLocalCursor.
Module B:=SourceSchedulerBlockOwnership.
Theorem local owner s lo hi:W.blocks s owner=(lo,hi)->lo<hi->exists out,
 W.consume owner s=Some(out,lo) /\ W.blocks out owner=(S lo,hi) /\
 W.reference out=W.reference s /\ W.used out=lo::W.used s /\
 forall other,other<>owner->W.blocks out other=W.blocks s other.
Proof.
 intros At Inside;unfold W.consume;rewrite At.
 assert(Test:(lo<?hi)=true)by(apply Nat.ltb_lt;exact Inside);rewrite Test.
 eexists;split;[reflexivity|cbn[W.blocks W.reference W.used];split;[apply B.same|split;[reflexivity|split;[reflexivity|]]]].
 intros other Different;apply B.read_other;exact Different.
Qed.
Theorem fresh n owner s raw lo:lo<n->exists out,
 W.consume owner(W.ticked s raw(P.Modify owner lo lo(C.next n lo)))=Some(out,lo) /\
 W.blocks out owner=(S lo,C.next n lo) /\ W.reference out=raw /\ W.used out=lo::W.used s.
Proof.
 intro Inside;assert(At:W.blocks(W.ticked s raw(P.Modify owner lo lo(C.next n lo)))owner=(lo,C.next n lo)).
 {cbn[W.ticked W.blocks];apply B.same. }
 destruct(local owner _ lo(C.next n lo)At(C.advances n lo Inside))as[out[Take[Block[Reference[Used Others]]]]].
 exists out;split;[exact Take|split;[exact Block|split;assumption]].
Qed.
Theorem saturated n owner s raw:
 W.consume owner(W.ticked s raw(P.Modify owner n n(C.next n n)))=None /\
 W.blocks(W.skip owner(W.ticked s raw(P.Modify owner n n(C.next n n))))owner=(S n,n) /\
 W.used(W.skip owner(W.ticked s raw(P.Modify owner n n(C.next n n))))=W.used s.
Proof.
 rewrite C.saturated;unfold W.consume,W.skip;cbn[W.ticked W.blocks];rewrite B.same,Nat.ltb_irrefl.
 split;[reflexivity|split;[cbn[W.blocks];apply B.same|reflexivity]].
Qed.
End SourceSchedulerCursorBranches.
Print Assumptions SourceSchedulerCursorBranches.fresh.
Print Assumptions SourceSchedulerCursorBranches.saturated.
