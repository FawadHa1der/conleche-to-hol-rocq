(** Full diagnostic counterparts of the source pending/installation errors.
    The same fold position survives erasure, and public CheckError rendering
    has the source code even for the liftFueled exhaustion tag. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import CachedPending SourcePendingError SourceCheckError SourceDiagnosticResult ScanTypes ScanDecimalRender.
Import ListNotations.
Unset Implicit Arguments.
Module SourceDiagnosticFailure.
Module R:=SourceDiagnosticResult.
Inductive Failure:=CheckFailure(error:R.Error)(pos:nat)|WrongRecord(pos slot actual:nat)
 |MissingRecord(pos slot:nat)|AndPinFailure(pos:nat).
Definition erase error:=match error with
 |CheckFailure e p=>CachedPending.CheckFailure(R.tag e)p|WrongRecord p j k=>CachedPending.WrongRecord p j k
 |MissingRecord p j=>CachedPending.MissingRecord p j|AndPinFailure p=>CachedPending.AndPinFailure p end.
Definition source error:=match error with
 |CheckFailure e _=>R.source e
 |WrongRecord _ j k=>SourceCheckError.Internal(ScanTypes.bytes("check phase: slot "%string)++ScanDecimalRender.digits j++ScanTypes.bytes(" holds record "%string)++ScanDecimalRender.digits k)
 |MissingRecord _ j=>SourceCheckError.Internal(ScanTypes.bytes("check phase: record "%string)++ScanDecimalRender.digits j++ScanTypes.bytes(" was never checked"%string))
 |AndPinFailure _=>SourceCheckError.Invalid(ScanTypes.bytes("`And` must be the standard `And`"%string))end.
Definition position error:=match error with CheckFailure _ p|WrongRecord p _ _|MissingRecord p _|AndPinFailure p=>p end.
Definition Result A:=(Failure+A)%type.
Definition eraseResult{A}(r:Result A):CachedPending.Result A:=match r with inl e=>inl(erase e)|inr a=>inr a end.
Theorem exit_code error:SourceCheckError.exitCode(source error)=SourcePendingError.code(erase error).
Proof. destruct error;try reflexivity;apply R.public_code. Qed.
Theorem fold_position error:position error=SourcePendingError.position(erase error).
Proof. destruct error;reflexivity. Qed.
Theorem accepted A(r:Result A)a:eraseResult r=inr a<->r=inr a.
Proof. destruct r;split;intro Equal;try discriminate;inversion Equal;reflexivity. Qed.
End SourceDiagnosticFailure.
Print Assumptions SourceDiagnosticFailure.exit_code.
