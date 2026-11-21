(** Both original blank-line branches restore the whole caller state. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontSkipCode AguaLFrontLineBodyAbort AguaLFrontLineInvokeAbort
 AguaLFrontLineBodyRun AguaLFrontLineInvocationRun.
Import ListNotations X64Words AguaL AguaLFrontSkipCode AguaLFrontLineBodyAbort AguaLFrontLineInvokeAbort
 AguaLFrontLineBodyRun AguaLFrontLineInvocationRun.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontBlankRun.
Local Opaque word byte U W invoke exec skipValue ld8 len8.
Theorem front_line_blank_run readLine p k declName recName exprName cursor s start ending:
 skipValue(heap s)whitespaceClasses cursor=start->
 ((U start<U(len8(heap s)243)/\ld8(heap s)243 start=Ok(W 10)/\ending=add start(W 1)) \/
 (U(len8(heap s)243)<=U start/\ending=W 0))->
 frontLineRun readLine p k declName recName exprName cursor s=Ok([W 1;ending],s).
Proof.
 intros Start End;unfold frontLineRun,frontLineBodyRun,frontLineStartRun,frontLineStart,frontLineEntry.
 cbn[heap locals localsInit nth setLoc Nat.eqb];rewrite Start.
 destruct End as[[Inside[Read Last]]|[Outside Last]];subst ending.
 - rewrite(proj2(Z.ltb_lt _ _)Inside);cbn[bind];rewrite Read;cbn[bind].
   change(U(W 10)=?10)with true;cbn[bind retVal heap];destruct s;reflexivity.
 - rewrite(proj2(Z.ltb_ge _ _)Outside);cbn[bind retVal heap];destruct s;reflexivity.
Qed.
End AguaLFrontBlankRun.
Print Assumptions AguaLFrontBlankRun.front_line_blank_run.
