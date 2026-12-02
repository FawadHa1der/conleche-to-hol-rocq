(** A source swap call retains invocation, actual reference ticks and
    its real returned reply. The stored replacement is a derived property
    of the constructed completion, never a call-definition premise. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefHistory SourceTypedRefTickRuns
 SourceTypedRefAnySwapProgress SourceTypedRefGetCall SourceTypedRefSwapCall.
Import ListNotations.
Unset Implicit Arguments.
Module SourceTypedRefSwapControl.
Section Values.
Context(V R:Type).
Definition Call who replacement s events out old:=exists mid,
 SourceTypedRefHistory.invoke V R who(SourceTypedRefHistory.Swap replacement)s=Some mid /\
 SourceTypedRefTickRuns.Runs V R mid events out /\
 SourceTypedRefProtocol.threads out who=SourceTypedRefProtocol.Returned(inl old).
Theorem actual who replacement s events out old:Call who replacement s events out old->
 SourceTypedRefHistory.Runs V R s(SourceTypedRefProtocol.Silent::map snd events)out.
Proof.
 intros(mid & Invoke & Ticks & Reply);eapply SourceTypedRefHistory.more;
 [eapply SourceTypedRefHistory.call;exact Invoke|apply SourceTypedRefGetCall.ticks;exact Ticks].
Qed.
Theorem complete who replacement s value:SourceTypedRefProtocol.Good value s->SourceTypedRefGetCall.Available V R who s->exists events out old,
 Call who replacement s events out old /\ length events<=3 /\
 SourceTypedRefGetCall.Available V R who out /\ SourceTypedRefProtocol.Good replacement out.
Proof.
 intros Good Ready.
 destruct(SourceTypedRefSwapCall.complete V R who replacement s value Good Ready)
 as(events & out & old & [mid[Invoke[Ticks[Cell Reply]]]] & Bound & Available & Valid).
 exists events,out,old;split.
 - exists mid;split;[exact Invoke|split;[exact Ticks|exact Reply]].
 - split;[exact Bound|split;assumption].
Qed.
End Values.
End SourceTypedRefSwapControl.
Print Assumptions SourceTypedRefSwapControl.actual.
Print Assumptions SourceTypedRefSwapControl.complete.
