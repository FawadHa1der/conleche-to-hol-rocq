(** Whole front_line invocation preserves its parsed-record long-number
    error.  All lexical/record observations below are actual interpreter calls. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontApplyRecCode AguaLFrontSkipCode
 AguaLFrontLineCode AguaLFrontLineEndAbort AguaLFrontLineBodyAbort.
Import ListNotations X64Words AguaL AguaLFrontApplyRecCode AguaLFrontSkipCode
 AguaLFrontLineCode AguaLFrontLineEndAbort AguaLFrontLineBodyAbort.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLineInvokeAbort.
Definition frontLineEntry s index:=State(heap s)(localsInit[index]).
Theorem front_line_invoke_long p fuel name skipName lineName declName recName exprName strName numName levelName
 s index skipValues skipped j pl idx a c d parsed endValues endState :
 lookup p name=Some(exactFrontLine skipName lineName declName recName exprName) ->
 lookup p skipName=Some(exactSkip whitespaceClasses) ->
 lookup p recName=Some(exactApplyRec strName numName levelName) ->
 invoke p(exec p(Datatypes.S fuel))skipName[index](frontLineEntry s index)=Ok(skipValues,skipped) ->
 U(skipValue(heap s)whitespaceClasses index)<U(len8(heap s)243) ->
 ld8(heap s)243(skipValue(heap s)whitespaceClasses index)=Ok(W 123) ->
 invoke p(exec p(Datatypes.S fuel))lineName
  [add(skipValue(heap s)whitespaceClasses index)(W 1)](frontLineStart(frontLineEntry s index))=Ok([j;pl;idx;a;c;d],parsed) ->
 U j<>0 ->0<U pl<7 ->(idx=applyRecNone \/ a=applyRecNone) ->
 invoke p(exec p(Datatypes.S fuel))skipName[j](frontLineFields parsed j pl idx a c d)=Ok(endValues,endState) ->
 LineEndGood(heap parsed)(skipValue(heap parsed)whitespaceClasses j) ->
 invoke p(exec p(Datatypes.S(Datatypes.S fuel)))name[index]s=Error(Aborted applyRecLong).
Proof.
 intros Lookup Skip Rec First Inside Brace Parsed Nonzero Kind Long Last End.
 pose proof(front_line_body_long p fuel skipName lineName declName recName exprName strName numName levelName
  (frontLineEntry s index)skipValues skipped j pl idx a c d parsed endValues endState
  Skip Rec First Inside Brace Parsed Nonzero Kind Long Last End)as Abort.
 unfold invoke;rewrite Lookup.
 change((r<-step p(exec p(Datatypes.S fuel))(frontLineBody skipName lineName declName recName exprName)(frontLineEntry s index);;
   let '(signal,after):=r in Ok(retVal signal,State(heap after)(locals s)))=Error(Aborted applyRecLong)).
 rewrite Abort;reflexivity.
Qed.
Print Assumptions front_line_invoke_long.
End AguaLFrontLineInvokeAbort.
