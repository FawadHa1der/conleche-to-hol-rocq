(** Complete actual front_line body equation. Every lexical and line_rec
    call is computed; only genuine application execution remains effectful. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontSkipCode AguaLFrontSkipExecution AguaLFrontSkipComplete
 AguaLFrontLineCode AguaLFrontLineBodyAbort AguaLFrontLineParsedRun AguaLFrontLineRecInvocation.
Import ListNotations X64Words AguaL AguaLFrontSkipCode AguaLFrontSkipExecution AguaLFrontSkipComplete
 AguaLFrontLineCode AguaLFrontLineBodyAbort AguaLFrontLineParsedRun AguaLFrontLineRecInvocation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLineBodyRun.
Definition frontLineStartRun readLine p k declName recName exprName s :=
 if U(locals s 3)<?U(len8(heap s)243) then
 b<-ld8(heap s)243(locals s 3);;
 if U b=?10 then Ok(Returned[W 1;add(locals s 3)(W 1)],s) else
 if U b=?123 then frontLineRecordsRun readLine p k declName recName exprName s
 else Ok(Returned[W 0;W 0],s)
 else Ok(Returned[W 1;W 0],s).
Definition frontLineBodyRun readLine p k declName recName exprName s :=
 frontLineStartRun readLine p k declName recName exprName(frontLineStart s).
Local Opaque word byte U W invoke ld8 len8 skipValue lineRecValue frontLineRecordsRun.
Theorem front_line_body_run readLine p fuel skipName lineName declName recName exprName s:
 lookup p skipName=Some(exactSkip whitespaceClasses)->
 (forall t index,heap t=heap s->invoke p(exec p(Datatypes.S fuel))lineName[index]t=
 Ok(readLine(heap s)index,t))->
 step p(exec p(Datatypes.S fuel))(frontLineBody skipName lineName declName recName exprName)s=
 frontLineBodyRun readLine p(exec p(Datatypes.S fuel))declName recName exprName s.
Proof.
 intros Skip Parsed;unfold frontLineBody,frontLineBodyRun,frontLineStartRun.
 cbn[step evalArgs evalE bind];rewrite(skip_complete p fuel whitespaceClasses skipName s(locals s 0)Skip).
 cbn[bind setLocs hd tl];fold(frontLineStart s).
 cbn[step evalC evalE evalCmp bind];unfold X64Words.eqb.
 change(U(W 10))with 10;change(U(W 123))with 123.
 destruct(U(locals(frontLineStart s)3)<?U(len8(heap(frontLineStart s))243))eqn:Inside;cbn[bind].
 - apply Z.ltb_lt in Inside.
   destruct(ld8(heap(frontLineStart s))243(locals(frontLineStart s)3))as[b|error]eqn:Read;cbn[bind];[|reflexivity].
   destruct(U b=?10);cbn[bind step evalArgs evalE];[reflexivity|].
   cbn[step evalC evalE evalCmp bind];rewrite(proj2(Z.leb_gt _ _)Inside);cbn[bind].
   rewrite Read;cbn[bind];unfold X64Words.eqb;change(U(W 123))with 123.
   destruct(U b=?123);cbn[negb bind];[|reflexivity].
   apply front_line_records_run;[exact Skip|].
   rewrite(Parsed(frontLineStart s)(add(locals(frontLineStart s)3)(W 1))eq_refl);reflexivity.
 - apply Z.ltb_ge in Inside;cbn[step evalC evalE evalCmp bind].
   rewrite(proj2(Z.leb_le _ _)Inside);reflexivity.
Qed.
End AguaLFrontLineBodyRun.
Print Assumptions AguaLFrontLineBodyRun.front_line_body_run.
