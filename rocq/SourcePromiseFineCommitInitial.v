(** The caller-owned references allocated by parInstall before commitLoop:
    zero worker statistics, four zero counters, and the exact stride guard
    for Live.new. Task spawning and prediction initialization are separate. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourcePromiseFineCommitState SourcePromiseFineSchedulerExecution
 SourceLiveReferenceInitial SourceLiveReferenceWrites SourcePoolLive SourceTypedRefProtocol
 SourceTypedRefGetCall SourceStats SourcePromiseSelfTimed.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePromiseFineCommitInitial.
Module C:=SourcePromiseFineCommitState.
Definition liveSize stride jobs:=if 0<?stride then jobs+1 else 0.
Definition initial ds hash base gate jobs stride:=C.state
 (SourcePromiseFineSchedulerExecution.initial ds hash base gate jobs)
 (SourceLiveReferenceInitial.initial(liveSize stride jobs))
 (@SourceTypedRefProtocol.initial SourceStats.WStats unit SourceStats.empty)
 (@SourceTypedRefProtocol.initial(list nat)unit(repeat 0 4)).
Theorem references ds hash base gate jobs stride who:
 let s:=initial ds hash base gate jobs stride in
 SourceLiveReferenceWrites.Model(SourcePoolLive.initial(liveSize stride jobs))(C.live s) /\
 SourceLiveReferenceWrites.Ready who(C.live s) /\
 SourceTypedRefProtocol.Good SourceStats.empty(C.self s) /\
 SourceTypedRefGetCall.Available SourceStats.WStats unit who(C.self s) /\
 SourceTypedRefProtocol.Good(repeat 0 4)(C.counters s) /\
 SourceTypedRefGetCall.Available(list nat)unit who(C.counters s).
Proof.
 cbv zeta;split;[apply SourceLiveReferenceInitial.initialized|].
 split;[apply SourceLiveReferenceInitial.available|].
 split;[apply SourceTypedRefProtocol.initial_good|].
 split;[left;reflexivity|].
 split;[apply SourceTypedRefProtocol.initial_good|left;reflexivity].
Qed.
Theorem caller ds hash base gate jobs stride:
 SourcePromiseSelfTimed.caller(C.live(initial ds hash base gate jobs stride))=
 (if 0<?stride then jobs else 0).
Proof.
 unfold SourcePromiseSelfTimed.caller,initial,SourceLiveReferenceInitial.initial,liveSize.
 cbn[C.live SourceLiveReferenceWrites.current];rewrite repeat_length.
 destruct(0<?stride);[rewrite Nat.add_sub;reflexivity|reflexivity].
Qed.
End SourcePromiseFineCommitInitial.
