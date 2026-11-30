(** A completed actual get retains every previously available observer;
    its own returned phase also makes the selected caller available. *)
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefGetCall SourceTypedRefAvailableFrames SourceTypedRefHistory.
From Stdlib Require Import Arith.PeanoNat.
Unset Implicit Arguments.
Module SourceTypedRefGetObservers.
Theorem complete(V R:Type)who s events out value:
 SourceTypedRefGetCall.Call V R who s events out value->forall observer,
 SourceTypedRefGetCall.Available V R observer s->SourceTypedRefGetCall.Available V R observer out.
Proof.
 intros(mid & Invoke & Ticks & Reply)observer Available;destruct(Nat.eq_dec observer who)as[Equal|Different].
 - subst observer;right;exists(inl value);exact Reply.
 - pose proof(SourceTypedRefAvailableFrames.invoke V R s who SourceTypedRefHistory.Get mid observer Invoke Different Available)as MidReady.
   pose proof(SourceTypedRefAvailableFrames.ticks V R mid events out Ticks observer MidReady)as Same.
   unfold SourceTypedRefGetCall.Available;rewrite Same;exact MidReady.
Qed.
End SourceTypedRefGetObservers.
Print Assumptions SourceTypedRefGetObservers.complete.
