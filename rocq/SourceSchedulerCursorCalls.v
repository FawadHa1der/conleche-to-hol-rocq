(** The exact cursorBlockSize=64 claim uses modifyGet: it returns the
    previous cursor and stores min n (cursor+64). Saturation at n means
    further claims contain no record; this is not an input-size bound. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefAtomic SourceSchedulerCountCalls.
Unset Implicit Arguments.
Module SourceSchedulerCursorCalls.
Module P:=SourceTypedRefProtocol.
Module H:=SourceTypedRefHistory.
Module C:=SourceTypedRefAtomic.
Module R:=SourceSchedulerCountCalls.
Definition blockSize:=64.
Definition next n cursor:=Nat.min n(cursor+blockSize).
Definition claim n cursor:=(cursor,next n cursor).
Definition run n owner(ref:R.Ref):option(R.Ref*nat*nat):=
 match C.run nat nat owner(H.ModifyGet(claim n))ref with
 |Some(out,inr lo)=>Some(out,lo,next n lo)|_=>None end.
Theorem complete n owner cursor ref:R.Ready cursor ref->exists out,
 run n owner ref=Some(out,cursor,next n cursor) /\ R.Ready(next n cursor)out.
Proof.
 intros[Good[Cell Quiet]];destruct(C.complete_good nat nat owner(H.ModifyGet(claim n))ref cursor Good Cell Quiet)
 as[out[result[events[Run[Trace[Reply[Valid[Stored All]]]]]]]].
 cbn[C.answer claim fst snd]in Reply,Valid,Stored;subst result.
 exists out;split;[unfold run;rewrite Run;reflexivity|split;[exact Valid|split;assumption]].
Qed.
Theorem bounds n cursor:cursor<=n->cursor<=next n cursor /\ next n cursor<=n.
Proof. intro Bound;unfold next,blockSize;split;[apply Nat.min_glb;lia|apply Nat.le_min_l]. Qed.
Theorem advances n cursor:cursor<n->cursor<next n cursor.
Proof. intro Inside;unfold next,blockSize;apply Nat.min_glb_lt;lia. Qed.
Theorem saturated n:next n n=n.
Proof. unfold next;apply Nat.min_l;lia. Qed.
End SourceSchedulerCursorCalls.
Print Assumptions SourceSchedulerCursorCalls.complete.
