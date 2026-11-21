(** Source-computed parts, live commit owner and chunk initialization
    feed actual commit self-installation and monitored checking. Positive
    part counts and initial-array equality are derived from jobs. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax CoreKnot SourceIndex CachedInstallDriver SourceIOEffects
 SourceDiagnosticFailure SourceDiagnosticParallelCommit SourceDiagnosticComplete SourcePoolMonitoredResults
 SourceDiagnosticConstructedChecks SourceDiagnosticSelfChecks SourceDiagnosticSelfCommit SourceDiagnosticSelfInstallState
 SourceInstallChunkInitialization SourceDiagnosticPromiseView SourceDiagnosticInstallPacket.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceDiagnosticSelfConfigured.
Module C:=SourceInstallChunkInitialization.
Module S:=SourceDiagnosticSelfCommit.
Module V:=SourceDiagnosticPromiseView.
Module P:=SourceDiagnosticInstallPacket.
Module O:=SourceDiagnosticParallelCommit.
Module F:=SourceDiagnosticFailure.
Module A:=CachedInstallDriver.
Definition owner jobs stride:=if stride=?0 then 0 else jobs.
Theorem owner_source jobs stride:owner jobs stride=(if 0<?stride then jobs+1 else 0)-1.
Proof. unfold owner;destruct stride;cbn;lia. Qed.
Definition initial(ds:list Declaration)jobs:=
 (C.promises V.Slot(length ds)(C.parts jobs),C.records P.Packet(length ds)(C.fineParts jobs)).
Theorem initial_exact ds jobs:initial ds jobs=SourceDiagnosticSelfInstallState.initial ds.
Proof.
 unfold initial;rewrite C.source_promises,C.source_records;unfold SourceDiagnosticSelfInstallState.initial,
 SourceDiagnosticSelfInstallState.initialRefs,SourceDiagnosticPromiseConstruction.SourceDiagnosticPromiseConstruction.initial,
 SourcePromiseSlots.SourcePromiseSlots.chunk;rewrite Nat.sub_0_r;reflexivity.
Qed.
Definition install mode fuel pins ds hash jobs stride:=S.loop mode fuel pins ds hash(C.parts jobs)(owner jobs stride)
 (fst(initial ds jobs))(snd(initial ds jobs))ds 0 0 0(SourceIndex.make Env_empty)[].
Theorem install_exact mode fuel pins ds hash jobs stride:install mode fuel pins ds hash jobs stride=
 S.run mode fuel pins ds hash(C.parts jobs)(owner jobs stride).
Proof. unfold install;rewrite initial_exact;reflexivity. Qed.
Local Opaque CoreKnot.checkFuel.
Definition run mode pins ds hash jobs stride t0 choices:=match install mode CoreKnot.checkFuel pins ds hash jobs stride with
 |None=>Return None
 |Some(O.Verdict(inl error))=>Return(Some(None,inl(F.source error,F.position error)))
 |Some(O.Verdict(inr installed))=>bind(SourcePoolMonitoredResults.check mode(A.environment installed)(A.pendingChecks installed)jobs stride t0 choices)
   (fun result=>Return(SourceDiagnosticConstructedChecks.collected installed result))
 |Some(O.Mispredicted k i reason)=>Return(Some(None,inl(O.mismatch k i reason)))end.
Theorem exact mode pins ds hash jobs stride t0 choices:run mode pins ds hash jobs stride t0 choices=
 SourceDiagnosticSelfChecks.run mode pins ds hash(C.parts jobs)(owner jobs stride)jobs stride t0 choices.
Proof. unfold run;rewrite install_exact;reflexivity. Qed.
Theorem accepted mode pins ds hash jobs stride t0 choices trace report env:
 Runs(run mode pins ds hash jobs stride t0 choices)trace(Normal(Some(report,inr env)))->
 SourceDiagnosticComplete.declarations mode pins ds=inr env.
Proof.
 intro Run;rewrite exact in Run.
 exact(SourceDiagnosticSelfChecks.accepted mode pins ds hash(C.parts jobs)(owner jobs stride)jobs stride t0 choices trace report env(C.parts_positive jobs)Run).
Qed.
End SourceDiagnosticSelfConfigured.
Print Assumptions SourceDiagnosticSelfConfigured.accepted.
