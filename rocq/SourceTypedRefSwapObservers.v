(** A completed actual swap preserves availability of all callers whose
    operations were already idle or returned at invocation. *)
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefGetCall SourceTypedRefSwapCall SourceTypedRefAvailableFrames SourceTypedRefHistory.
From Stdlib Require Import Arith.PeanoNat.
Unset Implicit Arguments.
Module SourceTypedRefSwapObservers.
Theorem complete(V R:Type)who replacement s events out old:
 SourceTypedRefSwapCall.Call V R who replacement s events out old->forall observer,
 SourceTypedRefGetCall.Available V R observer s->SourceTypedRefGetCall.Available V R observer out.
Proof.
 intros(mid & Invoke & Ticks & Cell & Reply)observer Available;destruct(Nat.eq_dec observer who)as[Equal|Different].
 - subst observer;right;exists(inl old);exact Reply.
 - pose proof(SourceTypedRefAvailableFrames.invoke V R s who(SourceTypedRefHistory.Swap replacement)mid observer Invoke Different Available)as MidReady.
   pose proof(SourceTypedRefAvailableFrames.ticks V R mid events out Ticks observer MidReady)as Same.
   unfold SourceTypedRefGetCall.Available;rewrite Same;exact MidReady.
Qed.
End SourceTypedRefSwapObservers.
Print Assumptions SourceTypedRefSwapObservers.complete.
