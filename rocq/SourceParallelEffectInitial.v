(** Shared allocation is the existing initialized commit state with all
    live actors attached and a fresh false stop reference. Array lengths
    cannot change, so the source helper identity is stable even while
    other workers update live cells and reporting reads them. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From ConLeche Require Import Syntax SourceParallelEffectMachine SourceParallelEffectProjection
 SourcePromiseFineCommitInitial SourcePromiseFineCommitState SourcePromiseFineSchedulerExecution
 SourceLiveCommands SourceLiveMachine SourceLiveMachineInvariant SourceLiveReferenceWrites
 SourceLiveReferenceInitial SourcePoolLive SourceTypedRefProtocol SourceStats SourcePromiseSelfTimed.
Unset Implicit Arguments.
Module SourceParallelEffectInitial.
Module M:=SourceParallelEffectMachine.
Module L:=SourceLiveMachine.
Module C:=SourcePromiseFineCommitInitial.
Section Result.
Context(T:Type).
Definition initial ds hash base gate jobs stride(programs:nat->SourceLiveCommands.Program T):=
 let s:=C.initial ds hash base gate jobs stride in
 M.state T(SourcePromiseFineCommitState.shared s)
 (L.state T(SourcePromiseFineCommitState.live s)(fun owner=>L.Running T(programs owner)))
 (@SourceTypedRefProtocol.initial bool unit false)(SourcePromiseFineCommitState.self s)(SourcePromiseFineCommitState.counters s).
Theorem commit ds hash base gate jobs stride programs:
 M.commit T(initial ds hash base gate jobs stride programs)=C.initial ds hash base gate jobs stride.
Proof. reflexivity. Qed.
Theorem caller mode fuel pins ds hash parts base gate jobs stride programs visits out:
 M.Trace T mode fuel pins ds hash parts base gate jobs(initial ds hash base gate jobs stride programs)visits out->
 SourcePromiseSelfTimed.caller(L.live T(M.live T out))=(if 0<?stride then jobs else 0).
Proof.
 intro Run;destruct(SourceParallelEffectProjection.live T mode fuel pins ds hash parts base gate jobs _ _ _ Run)
 as[projected[Actual Endpoints]].
 assert(Model:SourceLiveReferenceWrites.Model(SourcePoolLive.initial(C.liveSize stride jobs))
  (L.live T(M.live T(initial ds hash base gate jobs stride programs)))).
 { apply SourceLiveReferenceInitial.initialized. }
 destruct(SourceLiveMachineInvariant.trace T _ _ _ Actual _ Model)as[values[After[Current Start]]].
 unfold SourcePromiseSelfTimed.caller;rewrite Current.
 exact(C.caller ds hash base gate jobs stride).
Qed.
End Result.
End SourceParallelEffectInitial.
