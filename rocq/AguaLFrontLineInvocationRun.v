(** Whole front_line invocation including restoration of the caller's
    local frame. The equation includes every actual application error. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontSkipCode AguaLFrontLineCode
 AguaLFrontLineInvokeAbort AguaLFrontLineBodyRun AguaLFrontLineRecInvocation.
Import ListNotations X64Words AguaL AguaLFrontSkipCode AguaLFrontLineCode
 AguaLFrontLineInvokeAbort AguaLFrontLineBodyRun AguaLFrontLineRecInvocation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLineInvocationRun.
Definition frontLineRun readLine p k declName recName exprName index s :=
 r<-frontLineBodyRun readLine p k declName recName exprName(frontLineEntry s index);;
 let '(signal,after):=r in Ok(retVal signal,State(heap after)(locals s)).
Local Opaque word byte U W exec invoke frontLineBodyRun lineRecValue.
Theorem front_line_invocation_run readLine p fuel name skipName lineName declName recName exprName index s:
 lookup p name=Some(exactFrontLine skipName lineName declName recName exprName)->
 lookup p skipName=Some(exactSkip whitespaceClasses)->
 (forall t cursor,heap t=heap s->invoke p(exec p(Datatypes.S fuel))lineName[cursor]t=
 Ok(readLine(heap s)cursor,t))->
 invoke p(exec p(Datatypes.S(Datatypes.S fuel)))name[index]s=
 frontLineRun readLine p(exec p(Datatypes.S fuel))declName recName exprName index s.
Proof.
 intros Lookup Skip Parsed;unfold invoke at 1;rewrite Lookup.
 change((r<-step p(exec p(Datatypes.S fuel))(frontLineBody skipName lineName declName recName exprName)(frontLineEntry s index);;
 let '(signal,after):=r in Ok(retVal signal,State(heap after)(locals s)))=
 frontLineRun readLine p(exec p(Datatypes.S fuel))declName recName exprName index s).
 rewrite(front_line_body_run readLine p fuel skipName lineName declName recName exprName(frontLineEntry s index)Skip Parsed).
 reflexivity.
Qed.
End AguaLFrontLineInvocationRun.
Print Assumptions AguaLFrontLineInvocationRun.front_line_invocation_run.
