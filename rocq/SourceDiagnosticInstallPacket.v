(** Runtime fields of WRes. Proof fields erase; the index, complete result
    and good flag are stored and delivered without recomputing the worker. *)
From ConLeche Require Import Syntax SourceRecordInstall SourceDiagnosticResult SourceDiagnosticWorkerResult.
Unset Implicit Arguments.
Module SourceDiagnosticInstallPacket.
Module W:=SourceDiagnosticWorkerResult.
Definition Result:=SourceDiagnosticResult.Result SourceRecordInstall.Output.
Definition Packet:=(nat*Result*bool)%type.
Definition make k(r:Result)good:Packet:=(k,r,good).
Definition position(q:Packet):=fst(fst q).
Definition result(q:Packet):=snd(fst q).
Definition good(q:Packet):=snd q.
Definition computed mode fuel pins ds hash B slots vis k:Packet:=
 let r:=W.workerRes mode fuel pins ds hash B slots vis k in
 make k r(W.goodB ds hash B slots vis k r).
End SourceDiagnosticInstallPacket.
