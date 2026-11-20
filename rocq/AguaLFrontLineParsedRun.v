(** Computed line_rec output and whitespace drive front_line's real
    post-parser control. The parser contract is discharged for the artifact. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontSkipCode AguaLFrontSkipExecution AguaLFrontSkipComplete
 AguaLFrontLineCode AguaLFrontLineEndRun AguaLFrontLineRecInvocation.
Import ListNotations X64Words AguaL AguaLFrontSkipCode AguaLFrontSkipExecution AguaLFrontSkipComplete
 AguaLFrontLineCode AguaLFrontLineEndRun AguaLFrontLineRecInvocation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLineParsedRun.
Definition frontLineAfterRun p k declName recName exprName s :=
 if U(locals s 9)=?0 then Ok(Returned[W 0;W 0],s) else
 frontLineEndRun p k declName recName exprName(setLoc s 10(skipValue(heap s)whitespaceClasses(locals s 9))).
Definition frontLineRecordsRun readLine p k declName recName exprName s :=
 frontLineAfterRun p k declName recName exprName
 (setLocs s[9%nat;4%nat;5%nat;6%nat;7%nat;8%nat]
 (readLine(heap s)(add(locals s 3)(W 1)))).
Local Opaque word byte U W invoke skipValue lineRecValue frontLineEndRun.
Theorem front_line_after_run p fuel skipName declName recName exprName s:
 lookup p skipName=Some(exactSkip whitespaceClasses)->
 step p(exec p(Datatypes.S fuel))(frontLineAfterRecord skipName declName recName exprName)s=
 frontLineAfterRun p(exec p(Datatypes.S fuel))declName recName exprName s.
Proof.
 intro Skip;unfold frontLineAfterRecord,frontLineAfterRun.
 cbn[step evalC evalE evalCmp evalArgs bind];unfold X64Words.eqb;change(U(W 0))with 0.
 destruct(U(locals s 9)=?0);cbn[bind];[reflexivity|].
 rewrite(skip_complete p fuel whitespaceClasses skipName s(locals s 9)Skip).
 cbn[bind setLocs hd tl];apply front_line_end_run.
Qed.
Theorem front_line_records_run readLine p fuel skipName lineName declName recName exprName s:
 lookup p skipName=Some(exactSkip whitespaceClasses)->
 invoke p(exec p(Datatypes.S fuel))lineName[add(locals s 3)(W 1)]s=
 Ok(readLine(heap s)(add(locals s 3)(W 1)),s)->
 step p(exec p(Datatypes.S fuel))(frontLineRecords skipName lineName declName recName exprName)s=
 frontLineRecordsRun readLine p(exec p(Datatypes.S fuel))declName recName exprName s.
Proof.
 intros Skip Parsed;unfold frontLineRecords,frontLineRecordsRun.
 cbn[step evalArgs evalE bind X64CompilerBin.X64CompilerBin.evalBin];rewrite Parsed;cbn[bind].
 apply front_line_after_run;exact Skip.
Qed.
End AguaLFrontLineParsedRun.
Print Assumptions AguaLFrontLineParsedRun.front_line_records_run.
