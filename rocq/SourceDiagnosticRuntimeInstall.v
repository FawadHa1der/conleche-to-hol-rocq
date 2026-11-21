(** Constructed promise/reference installation followed by commit's
    actual done-record reads. This complete finite value-control execution
    has the serial installer's full result, including diagnostic text. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax CachedInstallDriver SourceDiagnosticRuntimeBuild SourceDiagnosticReferenceCommit
 SourceDiagnosticInstallPacket SourceInstallReadArray SourceDiagnosticConstructedInstall SourceDiagnosticConstructedParallel
 SourceDiagnosticParallelCommit SourceDiagnosticInstallFold SourceDiagnosticComplete SourcePredictionLookup SourcePublishedCommit.
Unset Implicit Arguments.
Module SourceDiagnosticRuntimeInstall.
Module B:=SourceDiagnosticRuntimeBuild.
Module C:=SourceDiagnosticReferenceCommit.
Module P:=SourceDiagnosticInstallPacket.
Module I:=SourceDiagnosticConstructedInstall.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts:nat)(owner:nat).
Definition run:=match B.build mode fuel pins ds hash parts(length ds)with
 |None=>None|Some(states,refs)=>option_map(@snd _ _)
   (C.run mode fuel pins ds(SourcePublishedCommit.counters ds hash parts)owner refs)end.
Theorem exact:0<parts->run=Some(I.run mode fuel pins ds hash parts).
Proof.
 intro Parts;destruct(B.all_records mode fuel pins ds hash parts Parts)
 as[states[refs[Built[Slots[Size Ready]]]]].
 assert(Refs:SourceInstallReadArray.Ready P.Packet(length ds)
   (P.computed mode fuel pins ds hash(SourcePredictionLookup.actual ds hash parts)
    (I.slots mode fuel pins ds hash parts)(SourcePublishedCommit.counters ds hash parts))refs).
 {split;[exact Size|exact Ready]. }
 destruct(C.exact mode fuel pins ds(SourcePublishedCommit.counters ds hash parts)owner hash
   (SourcePredictionLookup.actual ds hash parts)(I.slots mode fuel pins ds hash parts)refs Refs)
 as[final[Committed StillReady]].
 unfold run;rewrite Built;cbn;rewrite Committed;reflexivity.
Qed.
Theorem serial:0<parts->run=Some(SourceDiagnosticParallelCommit.Verdict
 (SourceDiagnosticInstallFold.install(SourceDiagnosticComplete.step mode fuel pins)ds CachedInstallDriver.initial)).
Proof. intro Parts;rewrite(exact Parts),(SourceDiagnosticConstructedParallel.exact mode fuel pins ds hash parts Parts);reflexivity. Qed.
End Program.
End SourceDiagnosticRuntimeInstall.
Print Assumptions SourceDiagnosticRuntimeInstall.exact.
Print Assumptions SourceDiagnosticRuntimeInstall.serial.
