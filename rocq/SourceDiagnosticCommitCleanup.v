(** The source's resolveAll decision is made from the actual commit
    outcome. On error it walks the final promise array, preserving every
    published value and making every remaining slot readable. Successful
    commits skip the walk. Scheduler stop/notification is separate. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax CachedInstallDriver SourceDiagnosticComplete SourceDiagnosticInstallFold
 SourceDiagnosticParallelCommit SourceDiagnosticSelfCommitState SourceDiagnosticPromiseFrames SourceDiagnosticPromiseView
 SourcePromiseCleanup SourcePromiseReady SourcePromiseSlots.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticCommitCleanup.
Module C:=SourceDiagnosticSelfCommitState.
Module O:=SourceDiagnosticParallelCommit.
Module V:=SourceDiagnosticPromiseView.
Module P:=SourcePromiseCleanup.
Definition needs(out:O.Outcome):bool:=match out with O.Verdict(inr _)=>false|_=>true end.
Definition cleanup owner verdict states:=if needs verdict then P.resolve V.Slot V.empty owner states else Some states.
Theorem cleanup_complete owner verdict states:SourceDiagnosticPromiseFrames.Ready states->exists next,
 cleanup owner verdict states=Some next /\ SourceDiagnosticPromiseFrames.Ready next /\
 (needs verdict=true->Forall(fun state=>exists value,V.read state=Some value)next) /\
 (needs verdict=true->Forall2(P.Resolved V.Slot V.empty)states next).
Proof.
 intro Ready;unfold cleanup;destruct(needs verdict)eqn:Need.
 - destruct(P.completes V.Slot V.empty owner states Ready)as[next[Run[Valid[Readable Related]]]].
   exists next;split;[exact Run|split;[exact Valid|split;intro;assumption]].
 - exists states;split;[reflexivity|split;[exact Ready|split;discriminate]].
Qed.
Section Program.
Variables(mode:CheckMode)(fuel:nat)(pins:list NatWfChecks.NatWfChecks.PinSet)
 (ds:list Declaration)(hash:Name->nat)(parts owner:nat).
Definition run:=match C.run mode fuel pins ds hash parts owner with
 |None=>None|Some(states,refs,verdict)=>match cleanup owner verdict states with
  |None=>None|Some next=>Some(next,refs,verdict)end end.
Theorem complete:0<parts->exists states refs,
 run=Some(states,refs,O.Verdict(SourceDiagnosticInstallFold.install(SourceDiagnosticComplete.step mode fuel pins)ds CachedInstallDriver.initial)) /\
 SourceDiagnosticPromiseFrames.Ready states.
Proof.
 intro Parts;destruct(C.complete mode fuel pins ds hash parts owner Parts)as[before[refs[Run Ready]]].
 destruct(cleanup_complete owner(O.Verdict(SourceDiagnosticInstallFold.install(SourceDiagnosticComplete.step mode fuel pins)ds CachedInstallDriver.initial))before Ready)
 as[after[Clean[Valid Rest]]].
 exists after,refs;split;[unfold run;rewrite Run,Clean;reflexivity|exact Valid].
Qed.
Theorem exact:0<parts->C.project run=Some(O.Verdict
 (SourceDiagnosticInstallFold.install(SourceDiagnosticComplete.step mode fuel pins)ds CachedInstallDriver.initial)).
Proof. intro Parts;destruct(complete Parts)as[states[refs[Run Ready]]];rewrite Run;reflexivity. Qed.
Theorem error_cleanup:0<parts->forall states refs verdict,
 C.run mode fuel pins ds hash parts owner=Some(states,refs,verdict)->needs verdict=true->exists next,
 run=Some(next,refs,verdict) /\ Forall(fun state=>exists value,V.read state=Some value)next /\
 Forall2(P.Resolved V.Slot V.empty)states next.
Proof.
 intros Parts states refs verdict Run Error.
 assert(Ready:SourceDiagnosticPromiseFrames.Ready states).
 {eapply C.preserves;[apply SourceDiagnosticPromiseFrames.initial|exact Run]. }
 destruct(cleanup_complete owner verdict states Ready)as[next[Clean[Valid[Readable Related]]]].
 exists next;split;[unfold run;rewrite Run,Clean;reflexivity|split;[apply Readable|apply Related];exact Error].
Qed.
End Program.
End SourceDiagnosticCommitCleanup.
Print Assumptions SourceDiagnosticCommitCleanup.complete.
Print Assumptions SourceDiagnosticCommitCleanup.error_cleanup.
