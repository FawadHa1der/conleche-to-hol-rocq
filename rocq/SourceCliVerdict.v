(** Exit values of actual computed normal CLI reports. Help is a separate
    zero-code outcome; a checked-input zero requires checker acceptance.
    No prediction-failure result is synthesized into a process verdict. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax SourceCliArgs SourceCliReport SourceDriverReport SourceDriverReportFacts
 SourceParallelPool SourcePendingError SourceParseOutput ExportLocated.
Unset Implicit Arguments.
Module SourceCliVerdict.
Definition reportCode report:option nat:=match report with
 |SourceDriverReport.ParseFailed reason=>Some(SourceParseOutput.code(ExportLocated.classification reason))
 |SourceDriverReport.Checked _(inr _)=>Some 0
 |SourceDriverReport.Checked _(inl(SourceParallelPool.CheckFailure reason))=>Some(SourcePendingError.code reason)
 |SourceDriverReport.Checked _(inl(SourceParallelPool.PredictionFailure _ _ _))=>None end.
Definition code outcome:option nat:=match outcome with
 |SourceCliReport.HelpShown=>Some 0|SourceCliReport.UsageError|SourceCliReport.ArgumentError _=>Some 3
 |SourceCliReport.Checked _ _ _ _ _ report=>reportCode report end.
Theorem report_range report status:reportCode report=Some status->status<4.
Proof.
 destruct report as[reason|n[result|env]];[|destruct result|];cbn[reportCode];intro Equal;try discriminate;inversion Equal;subst;
 [apply SourceParseOutput.code_range|apply SourcePendingError.code_range|lia].
Qed.
Theorem report_defined report:SourceDriverReportFacts.Ordinary report->exists status,reportCode report=Some status.
Proof. destruct report as[reason|n[result|env]];[|destruct result|];cbn[SourceDriverReportFacts.Ordinary];intro Good;try contradiction;eexists;reflexivity. Qed.
Theorem checked_zero report:reportCode report=Some 0->exists n env,report=SourceDriverReport.Checked n(inr env).
Proof.
 destruct report as[reason|n[result|env]];[|destruct result|];cbn[reportCode];intro Zero;try discriminate.
 - inversion Zero;exfalso;eapply SourceParseOutput.nonzero;eassumption.
 - inversion Zero;exfalso;eapply SourcePendingError.nonzero;eassumption.
 - exists n,env;reflexivity.
Qed.
Theorem zero outcome:code outcome=Some 0->outcome=SourceCliReport.HelpShown \/
 exists file mode stride jobs mark n env,outcome=SourceCliReport.Checked file mode stride jobs mark(SourceDriverReport.Checked n(inr env)).
Proof.
 destruct outcome as[| |message|file mode stride jobs mark report];cbn[code];intro Zero;try discriminate;[left;reflexivity|].
 destruct(checked_zero report Zero)as[n[env Equal]];subst report;right;exists file,mode,stride,jobs,mark,n,env;reflexivity.
Qed.
Theorem complete argv hardware pins inputs missing hash:
 exists outcome status,SourceCliReport.run argv hardware pins inputs missing hash=Some outcome /\
 code outcome=Some status /\ status<4.
Proof.
 unfold SourceCliReport.run;destruct(SourceCliArgs.dispatch argv hardware)as[|message| |file mode stride jobs mark].
 - exists SourceCliReport.HelpShown,0;repeat split;try reflexivity;lia.
 - exists(SourceCliReport.ArgumentError message),3;repeat split;try reflexivity;lia.
 - exists SourceCliReport.UsageError,3;repeat split;try reflexivity;lia.
 - destruct(SourceDriverReportFacts.complete mode pins(inputs file)missing hash jobs)as[report[Run Good]].
   destruct(report_defined report Good)as[status Code];rewrite Run.
   exists(SourceCliReport.Checked file mode stride jobs mark report),status;split;[reflexivity|split;[exact Code|eapply report_range;exact Code]].
Qed.
End SourceCliVerdict.
Print Assumptions SourceCliVerdict.zero.
Print Assumptions SourceCliVerdict.complete.
