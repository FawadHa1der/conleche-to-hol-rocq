(** The self-install branch updates cst entries two and three using
    the exact source array.modify callback inside an actual reference
    modifyGet. Out-of-bounds entries follow the source no-op behavior. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceTypedRefProtocol SourceTypedRefGetCall SourceTypedRefModifyCall SourcePredictChunk.
Unset Implicit Arguments.
Module SourceParallelCommitCounters.
Definition update t0 t1(values:list nat):=
 SourcePredictChunk.modify 3(fun value=>value+(t1-t0))(SourcePredictChunk.modify 2(fun value=>value+1)values).
Definition callback t0 t1(values:list nat):=(tt,update t0 t1 values).
Theorem complete who t0 t1 s value:
 @SourceTypedRefProtocol.Good(list nat)unit value s->SourceTypedRefGetCall.Available(list nat)unit who s->exists events out actual,
 SourceTypedRefModifyCall.Call(list nat)unit who(callback t0 t1)s events out actual /\
 SourceTypedRefGetCall.Available(list nat)unit who out /\
 SourceTypedRefProtocol.Good(update t0 t1 actual)out.
Proof.
 intros Good Ready;destruct(SourceTypedRefModifyCall.complete(list nat)unit who(callback t0 t1)s value Good Ready)as(events & out & actual & Call & Bound & Available & After).
 exists events,out,actual;split;[exact Call|split;assumption].
Qed.
Theorem initial:@SourceTypedRefProtocol.Good(list nat)unit(repeat 0 4)(SourceTypedRefProtocol.initial(repeat 0 4)).
Proof. apply SourceTypedRefProtocol.initial_good. Qed.
End SourceParallelCommitCounters.
Print Assumptions SourceParallelCommitCounters.complete.
