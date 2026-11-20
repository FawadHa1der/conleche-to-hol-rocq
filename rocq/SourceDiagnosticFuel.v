(** The actual zero-fuel core has distinct source messages for each entry
    point. These are internal failures; liftFueled's decline is separate. *)
From Stdlib Require Import Strings.String.
From ConLeche Require Import Syntax BlockInstall CachedExecutable SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticCore ScanTypes.
Unset Implicit Arguments.
Module SourceDiagnosticFuel.
Module R:=SourceDiagnosticResult.
Module S:=SourceDiagnosticState.
Module C:=SourceDiagnosticCore.
Definition exhausted{A}(message:string):S.CheckCM A:=fun _=>R.fail BlockInstallation.Internal BlockInstallation.CoreWhnfLoopFuel(ScanTypes.bytes message).
Definition zero:=C.mkCoreFns
 (fun _ _ _=>exhausted("fuel exhausted: whnfCore"%string))
 (fun _ _=>exhausted("fuel exhausted: whnf"%string))
 (fun _ _=>exhausted("fuel exhausted: infer"%string))
 (fun _ _ _=>exhausted("fuel exhausted: defeq"%string))
 (fun _ _ _=>exhausted("fuel exhausted: defeq"%string))
 (fun _ _=>exhausted("fuel exhausted: infer"%string)).
Theorem related mode fe:C.Related zero(CachedExecutable.knot mode fe 0).
Proof. constructor;intros;intro s;reflexivity. Qed.
End SourceDiagnosticFuel.
Print Assumptions SourceDiagnosticFuel.related.
