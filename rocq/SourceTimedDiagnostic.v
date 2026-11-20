(** Concrete timed serial phases use the fully constructed checker.  This
    joins the two loop bodies; checkDeclsIO's outer phase reports, persistent
    marking and dedicated task boundary are subsequent caller operations. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax CoreKnot SourceIndex CachedInstallDriver SourceDiagnosticFailure
 SourceDiagnosticComplete SourceDiagnosticDriver SourceDiagnosticInstallFold SourceDiagnosticCheckFold SourceDiagnosticExecutable
 SourceStats SourceIOEffects SourceIOTraceFacts SourceIOControl SourceTimedInstall SourceTimedCheck.
Import ListNotations SourceIOEffects SourceIOTraceFacts SourceIOControl.
Unset Implicit Arguments.
Module SourceTimedDiagnostic.
Module F:=SourceDiagnosticFailure.
Module I:=SourceDiagnosticInstallFold.
Module C:=SourceDiagnosticCheckFold.
Module S:=SourceStats.
Local Opaque CoreKnot.checkFuel SourceDiagnosticComplete.step SourceDiagnosticExecutable.core.
Record Report:=mkReport{installStats:S.WStats;checkStats:option S.WStats;verdict:F.Result Env}.
Definition afterInstall mode stride t0 stats(result:F.Result CachedInstallDriver.Accumulator):Program Report:=match result with
 |inl error=>Return(mkReport stats None(inl error))
 |inr p=>bind(SourceTimedCheck.loop(SourceDiagnosticExecutable.core mode)stride
   (length(CachedInstallDriver.pendingChecks p))t0(CachedInstallDriver.environment p)(CachedInstallDriver.pendingChecks p)0 S.empty)
   (fun '(checks,result)=>Return(mkReport stats(Some checks)(match result with
    |inl error=>inl error|inr _=>inr(SourceIndex.environment(CachedInstallDriver.environment p))end)))end.
Definition run mode pins stride total t0 ds:Program Report:=
 bind(SourceTimedInstall.loop(SourceDiagnosticComplete.step mode CoreKnot.checkFuel pins)stride total t0 ds 0 CachedInstallDriver.initial S.empty)
 (fun '(stats,result)=>afterInstall mode stride t0 stats result).
Theorem normal mode pins stride total t0 ds events report:
 Runs(run mode pins stride total t0 ds)events(Normal report)->
 verdict report=SourceDiagnosticComplete.declarations mode pins ds.
Proof.
 unfold run;intro Run;destruct(SourceIOEffects.bind_normal_inv _ _ _ _ _ _ Run)
 as[[stats installed][before[after[Events[Install Next]]]]].
 destruct(SourceTimedInstall.normal _ stride total t0 ds 0 CachedInstallDriver.initial S.empty before stats installed Install)as[Installed Count].
 unfold afterInstall in Next;unfold SourceDiagnosticComplete.declarations,SourceDiagnosticDriver.checkDecls,C.checkDecls.
 rewrite <-Installed;destruct installed as[error|p].
 - inversion Next;reflexivity.
 - destruct(SourceIOEffects.bind_normal_inv _ _ _ _ _ _ Next)as[[checks checked][first[last[CheckEvents[Check Done]]]]].
   destruct(SourceTimedCheck.normal _ stride(length(CachedInstallDriver.pendingChecks p))t0
     (CachedInstallDriver.environment p)(CachedInstallDriver.pendingChecks p)0 S.empty first checks checked Check)as[Checked CheckCount].
   rewrite <-Checked;destruct checked as[error|[]];inversion Done;reflexivity.
Qed.
Theorem no_exit mode pins stride total t0 ds:NoExit(run mode pins stride total t0 ds).
Proof.
 unfold run;apply no_exit_bind;[apply SourceTimedInstall.no_exit|].
 intros[stats[error|p]];unfold afterInstall;[constructor|].
 apply no_exit_bind;[apply SourceTimedCheck.no_exit|intros[checks[error|[]]];constructor].
Qed.
End SourceTimedDiagnostic.
Print Assumptions SourceTimedDiagnostic.normal.
Print Assumptions SourceTimedDiagnostic.no_exit.
