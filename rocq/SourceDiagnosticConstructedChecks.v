(** Computed logical parallel installation followed by actual typed
    monitored-check IO. A complete finite execution has the full serial
    result. Native install scheduling and owner IO are separate boundaries. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax CoreKnot SourceIndex CachedInstallDriver SourceStats SourceIOEffects
 SourceDriverDiagnostic SourceDiagnosticFailure SourceDiagnosticComplete SourceDiagnosticDriver SourceDiagnosticCheckFold
 SourceDiagnosticExecutable SourceDiagnosticInstallFold SourceDiagnosticParallelCommit SourceDiagnosticConstructedInstall
 SourcePoolMonitoredResults SourceDiagnosticParallelChecks SourcePoolMonitoredDeclarations
 SourcePublishedCommit SourceConstructedParallel.
Import ListNotations SourceIOEffects.
Unset Implicit Arguments.
Module SourceDiagnosticConstructedChecks.
Module A:=CachedInstallDriver.
Module D:=SourceDriverDiagnostic.
Module F:=SourceDiagnosticFailure.
Module P:=SourceDiagnosticParallelCommit.
Module C:=SourceDiagnosticConstructedInstall.
Module M:=SourcePoolMonitoredResults.
Local Opaque SourceDiagnosticComplete.step SourceDiagnosticExecutable.core CoreKnot.checkFuel.
Definition finish installed(result:D.Result unit):D.Result Env:=match result with
 |inl error=>inl error|inr _=>inr(SourceIndex.environment(A.environment installed))end.
Definition collected installed(result:option(SourceStats.PoolRep*D.Result unit)):=
 option_map(fun pair=>(Some(fst pair),finish installed(snd pair)))result.
Definition run mode pins ds hash parts jobs stride t0 choices:
 Program(option(option SourceStats.PoolRep*D.Result Env)):=
 match C.run mode CoreKnot.checkFuel pins ds hash parts with
 |P.Verdict(inl error)=>Return(Some(None,inl(F.source error,F.position error)))
 |P.Verdict(inr installed)=>bind(M.check mode(A.environment installed)(A.pendingChecks installed)jobs stride t0 choices)
   (fun result=>Return(collected installed result))
 |P.Mispredicted k i reason=>Return(Some(None,inl(P.mismatch k i reason)))end.
Theorem accepted mode pins ds hash parts jobs stride t0 choices trace report env:0<parts->
 Runs(run mode pins ds hash parts jobs stride t0 choices)trace(Normal(Some(report,inr env)))->
 SourceDiagnosticComplete.declarations mode pins ds=inr env.
Proof.
 intros Parts Run;unfold run in Run.
 destruct(C.run mode CoreKnot.checkFuel pins ds hash parts)as[[error|installed]|k i reason]eqn:Installed;
 [inversion Run| |inversion Run].
 destruct(bind_normal_inv _ _ _ _ _ _ Run)as[result[before[after[Events[Body Last]]]]].
 destruct result as[[rep verdict]|];[destruct verdict as[error|[]]|];inversion Last;subst.
 exact(SourceDiagnosticParallelChecks.accepted mode pins ds hash parts
 (C.slots mode CoreKnot.checkFuel pins ds hash parts)(SourcePublishedCommit.counters ds hash parts)
 (SourceConstructedParallel.replies ds)installed jobs stride t0 choices before rep Installed Body).
Qed.
End SourceDiagnosticConstructedChecks.
Print Assumptions SourceDiagnosticConstructedChecks.accepted.
