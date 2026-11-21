(** An actual reference tick preserves an inactive caller's phase: that
    caller cannot itself tick while idle or holding a returned reply. *)
From Stdlib Require Import Arith.PeanoNat.
From ConLeche Require Import SourceTypedRefQuiet SourceTypedRefProtocol SourceTypedRefThreadFrames.
Unset Implicit Arguments.
Module SourceTypedRefQuietTicks.
Section Values.
Context(V R:Type).
Theorem preserved s caller out event who:
 SourceTypedRefQuiet.Quiet V R(SourceTypedRefProtocol.threads s who)->SourceTypedRefProtocol.tick caller s=Some(out,event)->
 SourceTypedRefProtocol.threads out who=SourceTypedRefProtocol.threads s who.
Proof.
 intros Quiet Tick;destruct(Nat.eq_dec who caller)as[Same|Different].
 - subst caller;rewrite(SourceTypedRefQuiet.no_tick V R s who Quiet)in Tick;discriminate.
 - exact(SourceTypedRefThreadFrames.tick_other V R s caller out event Tick who Different).
Qed.
End Values.
End SourceTypedRefQuietTicks.
Print Assumptions SourceTypedRefQuietTicks.preserved.
