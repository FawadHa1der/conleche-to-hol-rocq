(** The complete actual worker installStep, with source diagnostics for
    both separable values and all immediate declaration kinds. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax CachedState SourceIndex SourceCheckerSplit SourceRecordInstall
 SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticValueInstall SourceDiagnosticComplete.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticRecordInstall.
Module R:=SourceDiagnosticResult.
Module V:=SourceDiagnosticValueInstall.
Definition installStep mode fuel pins W d:R.Result SourceRecordInstall.Output:=
 match V.valueStep W d with
 |Some(inr(ci,vg))=>R.ret([ci],[],Some vg)
 |Some(inl error)=>inl error
 |None=>match SourceDiagnosticComplete.step mode fuel pins W d CachedState.empty with
   |inl error=>inl error
   |inr(next,_)=>R.ret(rev(env_consts(SourceIndex.environment next)),rev(env_tables(SourceIndex.environment next)),None)
   end end.
Theorem erase mode fuel pins W d:R.erase(installStep mode fuel pins W d)=SourceRecordInstall.installStep mode fuel pins W d.
Proof.
 unfold installStep,SourceRecordInstall.installStep;rewrite <-V.erase.
 destruct(V.valueStep W d)as[[error|[ci vg]]|];try reflexivity;cbn[option_map].
 unfold SourceRecordInstall.immediate;rewrite <-(SourceDiagnosticComplete.step_refines mode fuel pins W d CachedState.empty).
 unfold SourceDiagnosticState.erase.
 destruct(SourceDiagnosticComplete.step mode fuel pins W d CachedState.empty)as[error|[next st]];reflexivity.
Qed.
Theorem accepted mode fuel pins W d output:installStep mode fuel pins W d=inr output<->
 SourceRecordInstall.installStep mode fuel pins W d=inr output.
Proof. rewrite <-erase; symmetry;apply R.accepted. Qed.
End SourceDiagnosticRecordInstall.
Print Assumptions SourceDiagnosticRecordInstall.erase.
Print Assumptions SourceDiagnosticRecordInstall.accepted.
