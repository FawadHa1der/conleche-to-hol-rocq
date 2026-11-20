(** Normal completion of the actual dedicated-task/reference pool preserves
    the complete checker result, including diagnostics. The checker core is
    fixed to the executable knot; no implementation correspondence is assumed. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import SourceDiagnosticPoolTasks SourceDiagnosticPoolTaskCollected
 SourceDiagnosticExecutable SourceDiagnosticCheckFold.
Unset Implicit Arguments.
Module SourceDiagnosticFullPool.
Module T:=SourceDiagnosticPoolTasks.
Theorem exact mode fe pcs count out result:0<count->
 T.Runs(SourceDiagnosticExecutable.core mode)fe pcs(T.initial count(length pcs))out->
 T.finish pcs out=Some result->
 result=SourceDiagnosticCheckFold.walk(SourceDiagnosticExecutable.core mode)fe pcs.
Proof.
 intros Positive Trace Finish.
 exact(SourceDiagnosticPoolTaskCollected.exact mode(SourceDiagnosticExecutable.core mode)
   fe pcs count out result(SourceDiagnosticExecutable.core_related mode)Positive Trace Finish).
Qed.
End SourceDiagnosticFullPool.
Print Assumptions SourceDiagnosticFullPool.exact.
