(** Exact whole front_line lexical rejections, including restoration of the
    caller frame. These branches never enter an application function. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontSkipCode AguaLFrontLineBodyAbort
 AguaLFrontLineInvokeAbort AguaLFrontLineBodyRun AguaLFrontLineInvocationRun AguaLFrontLineRejectModel AguaLFrontLineParsedRun.
Import ListNotations X64Words AguaL AguaLFrontSkipCode AguaLFrontLineBodyAbort
 AguaLFrontLineInvokeAbort AguaLFrontLineBodyRun AguaLFrontLineInvocationRun AguaLFrontLineRejectModel AguaLFrontLineParsedRun.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLineRejectWhole.
Local Opaque word byte U W add ld8 len8 skipValue frontLineRecordsRun.
Theorem bad_open readLine p k declName recName exprName cursor s value:
 let start:=skipValue(heap s)whitespaceClasses cursor in
 U start<U(len8(heap s)243)->ld8(heap s)243 start=Ok value->U value<>10->U value<>123->
 frontLineRun readLine p k declName recName exprName cursor s=Ok([W 0;W 0],s).
Proof.
 cbn beta zeta;intros Inside Read NotNewline NotBrace.
 unfold frontLineRun,frontLineBodyRun,frontLineStartRun,frontLineStart,frontLineEntry.
 cbn[heap locals localsInit nth setLoc Nat.eqb].
 rewrite(proj2(Z.ltb_lt _ _)Inside),Read;cbn[bind].
 rewrite(proj2(Z.eqb_neq _ _)NotNewline),(proj2(Z.eqb_neq _ _)NotBrace).
 cbn[bind retVal heap setLoc];destruct s;reflexivity.
Qed.
Theorem zero_object readLine p k declName recName exprName cursor s:
 let start:=skipValue(heap s)whitespaceClasses cursor in
 U start<U(len8(heap s)243)->ld8(heap s)243 start=Ok(W 123)->
 hd(W 0)(readLine(heap s)(add start(W 1)))=W 0->
 frontLineRun readLine p k declName recName exprName cursor s=Ok([W 0;W 0],s).
Proof.
 cbn beta zeta;intros Inside Brace Zero.
 unfold frontLineRun,frontLineBodyRun,frontLineStartRun,frontLineStart,frontLineEntry.
 cbn[heap locals localsInit nth setLoc Nat.eqb].
 rewrite(proj2(Z.ltb_lt _ _)Inside),Brace;cbn[bind].
 change(U(W 123)=?10)with false;change(U(W 123)=?123)with true.
 rewrite zero_endpoint.
 2:{ cbn[heap locals setLoc Nat.eqb];exact Zero. }
 cbn[bind retVal recordsState heap setLocs setLoc];destruct s;reflexivity.
Qed.
Theorem trailing_object readLine p k declName recName exprName cursor s value:
 let start:=skipValue(heap s)whitespaceClasses cursor in
 let endpoint:=hd(W 0)(readLine(heap s)(add start(W 1)))in
 let stop:=skipValue(heap s)whitespaceClasses endpoint in
 U start<U(len8(heap s)243)->ld8(heap s)243 start=Ok(W 123)->
 U endpoint<>0->U stop<U(len8(heap s)243)->ld8(heap s)243 stop=Ok value->U value<>10->
 frontLineRun readLine p k declName recName exprName cursor s=Ok([W 0;W 0],s).
Proof.
 cbn beta zeta;intros Inside Brace Nonzero Stop Read NotNewline.
 unfold frontLineRun,frontLineBodyRun,frontLineStartRun,frontLineStart,frontLineEntry.
 cbn[heap locals localsInit nth setLoc Nat.eqb].
 rewrite(proj2(Z.ltb_lt _ _)Inside),Brace;cbn[bind].
 change(U(W 123)=?10)with false;change(U(W 123)=?123)with true.
 rewrite trailing_input with(value:=value)by(cbn[heap locals setLoc Nat.eqb localsInit nth];assumption).
 cbn[bind retVal recordsState heap setLocs setLoc];destruct s;reflexivity.
Qed.
End AguaLFrontLineRejectWhole.
Print Assumptions AguaLFrontLineRejectWhole.bad_open.
Print Assumptions AguaLFrontLineRejectWhole.zero_object.
Print Assumptions AguaLFrontLineRejectWhole.trailing_object.
