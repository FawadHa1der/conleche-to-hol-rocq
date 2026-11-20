(** Public driver errors include both rich checker failures and worker IO
    failures, with exact source text and fold position and no invented tag. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat.
From ConLeche Require Import Syntax SourceCheckError SourceDiagnosticFailure SourceDiagnosticOutput
 SourceDriverText SourceAcceptedOutput ScanTypes.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDriverDiagnostic.
Module F:=SourceDiagnosticFailure.
Definition Failure:=(SourceCheckError.Error*nat)%type.
Definition Result A:=(Failure+A)%type.
Definition fromCheck{A}(result:F.Result A):Result A:=match result with
 |inl error=>inl(F.source error,F.position error)|inr value=>inr value end.
Definition workerFailure(error:list nat):Failure:=
 (SourceCheckError.Internal(ScanTypes.bytes("check phase: the worker failed: "%string)++error),0).
Definition stderr mode ds(error:Failure)now started:=ScanTypes.bytes("con-leche: "%string)++
 SourceCheckError.render(fst error)++SourceDriverText.location ds(snd error)++
 ScanTypes.bytes(" ("%string)++SourceAcceptedOutput.modeTag mode++ScanTypes.bytes(") t="%string)++
 SourceDriverText.msSecs(now-started)++ScanTypes.bytes("s"%string)++[10].
Definition code(error:Failure):=SourceCheckError.exitCode(fst error).
Theorem accepted A(result:F.Result A)value:fromCheck result=inr value<->result=inr value.
Proof. destruct result;split;intro Equal;try discriminate;inversion Equal;reflexivity. Qed.
Theorem checked_output mode ds error now started:
 stderr mode ds(F.source error,F.position error)now started=SourceDiagnosticOutput.stderr mode ds error now started.
Proof. reflexivity. Qed.
Theorem worker_code error:code(workerFailure error)=3.
Proof. reflexivity. Qed.
Theorem range error:code error<4 /\ code error<>0.
Proof. destruct error as[error position];destruct error;split;repeat constructor;discriminate. Qed.
End SourceDriverDiagnostic.
Print Assumptions SourceDriverDiagnostic.accepted.
Print Assumptions SourceDriverDiagnostic.checked_output.
