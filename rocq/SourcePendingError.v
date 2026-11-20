(** Source pending-check failures retain their exit code and complete
    diagnostics where the existing error datatype carries every payload.
    BlockError display payload reconstruction remains deliberately partial. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat.
From ConLeche Require Import ScanTypes ScanDecimalRender CachedPending SourceCheckError.
Import ListNotations.
Unset Implicit Arguments.
Module SourcePendingError.
Definition code error:=match error with
 |CachedPending.CheckFailure reason _=>SourceCheckError.blockExit reason
 |CachedPending.AndPinFailure _=>1|_=>3 end.
Definition position error:=match error with
 |CachedPending.CheckFailure _ p|CachedPending.AndPinFailure p|CachedPending.WrongRecord p _ _|CachedPending.MissingRecord p _=>p end.
Definition payload error:option SourceCheckError.Error:=match error with
 |CachedPending.CheckFailure _ _=>None
 |CachedPending.AndPinFailure _=>Some(SourceCheckError.Invalid(ScanTypes.bytes("`And` must be the standard `And`"%string)))
 |CachedPending.WrongRecord _ slot actual=>Some(SourceCheckError.Internal(ScanTypes.bytes("check phase: slot "%string)++
   ScanDecimalRender.digits slot++ScanTypes.bytes(" holds record "%string)++ScanDecimalRender.digits actual))
 |CachedPending.MissingRecord _ slot=>Some(SourceCheckError.Internal(ScanTypes.bytes("check phase: record "%string)++
   ScanDecimalRender.digits slot++ScanTypes.bytes(" was never checked"%string)))end.
Theorem payload_code error full:payload error=Some full->SourceCheckError.exitCode full=code error.
Proof. destruct error;cbn[payload];intro Equal;try discriminate;inversion Equal;reflexivity. Qed.
Theorem nonzero error:code error<>0.
Proof. destruct error;[apply SourceCheckError.nonzero|discriminate|discriminate|discriminate]. Qed.
Theorem code_range error:code error<4.
Proof. destruct error;[apply SourceCheckError.code_range|repeat constructor|repeat constructor|repeat constructor]. Qed.
End SourcePendingError.
Print Assumptions SourcePendingError.payload_code.
