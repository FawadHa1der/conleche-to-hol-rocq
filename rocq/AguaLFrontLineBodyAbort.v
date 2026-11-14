(** Full actual front_line body error along an observed parsed-record path.
    The remaining record-parser specification is explicit in the real call
    observation; no source parsing success is assumed to imply that call. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontApplyRecCode AguaLFrontSkipCode AguaLFrontSkipExecution
 AguaLFrontLineCode AguaLFrontLineEndAbort AguaLFrontLineParsedAbort.
Import ListNotations X64Words AguaL AguaLFrontApplyRecCode AguaLFrontSkipCode AguaLFrontSkipExecution
 AguaLFrontLineCode AguaLFrontLineEndAbort AguaLFrontLineParsedAbort.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLineBodyAbort.
Definition frontLineStart s :=setLoc s 3(skipValue(heap s)whitespaceClasses(locals s 0)).
Definition frontLineFields s j pl idx a c d :=setLocs s[9%nat;4%nat;5%nat;6%nat;7%nat;8%nat][j;pl;idx;a;c;d].
Local Opaque U W word byte invoke skipValue ld8 len8 frontLineAfterRecord.
Theorem front_line_body_long p fuel skipName lineName declName recName exprName strName numName levelName
 s skipValues skipped j pl idx a c d parsed endValues endState :
 lookup p skipName=Some(exactSkip whitespaceClasses) ->
 lookup p recName=Some(exactApplyRec strName numName levelName) ->
 invoke p(exec p(Datatypes.S fuel))skipName[locals s 0]s=Ok(skipValues,skipped) ->
 U(skipValue(heap s)whitespaceClasses(locals s 0))<U(len8(heap s)243) ->
 ld8(heap s)243(skipValue(heap s)whitespaceClasses(locals s 0))=Ok(W 123) ->
 invoke p(exec p(Datatypes.S fuel))lineName
  [add(skipValue(heap s)whitespaceClasses(locals s 0))(W 1)](frontLineStart s)=Ok([j;pl;idx;a;c;d],parsed) ->
 U j<>0 ->0<U pl<7 ->(idx=applyRecNone \/ a=applyRecNone) ->
 invoke p(exec p(Datatypes.S fuel))skipName[j](frontLineFields parsed j pl idx a c d)=Ok(endValues,endState) ->
 LineEndGood(heap parsed)(skipValue(heap parsed)whitespaceClasses j) ->
 step p(exec p(Datatypes.S fuel))(frontLineBody skipName lineName declName recName exprName)s=Error(Aborted applyRecLong).
Proof.
 intros Skip Rec First Inside Brace Parsed Nonzero Kind Long Last End.
 destruct(skip_invoke p(Datatypes.S fuel)whitespaceClasses skipName s(locals s 0)skipValues skipped Skip First)as[Values Same].
 subst skipValues skipped;unfold frontLineBody.
 cbn[step evalArgs evalE bind];rewrite First;cbn[bind setLocs hd tl].
 cbn[step evalC evalE evalCmp bind setLoc locals heap Nat.eqb].
 rewrite(proj2(Z.ltb_lt _ _)Inside);cbn[bind setLoc heap locals Nat.eqb];rewrite Brace;cbn[bind].
 unfold X64Words.eqb;change(U(W 123)=?U(W 10))with false;cbn[bind setLoc heap locals Nat.eqb].
 rewrite(proj2(Z.leb_gt _ _)Inside);cbn[bind setLoc heap locals Nat.eqb];rewrite Brace;cbn[bind].
 unfold X64Words.eqb;rewrite Z.eqb_refl;cbn[negb bind].
 change(step p(exec p(Datatypes.S fuel))(frontLineRecords skipName lineName declName recName exprName)(frontLineStart s)=Error(Aborted applyRecLong)).
 unfold frontLineRecords;cbn[step evalArgs evalE bind frontLineStart setLoc locals Nat.eqb].
 change(X64CompilerBin.X64CompilerBin.evalBin X64CompilerBin.X64CompilerBin.BAdd
   (skipValue(heap s)whitespaceClasses(locals s 0))(W 1))with(add(skipValue(heap s)whitespaceClasses(locals s 0))(W 1)).
 fold(frontLineStart s);rewrite Parsed;cbn[bind].
 change(step p(exec p(Datatypes.S fuel))(frontLineAfterRecord skipName declName recName exprName)
   (frontLineFields parsed j pl idx a c d)=Error(Aborted applyRecLong)).
 apply(front_line_parsed_long p fuel skipName declName recName exprName strName numName levelName
   (frontLineFields parsed j pl idx a c d)endValues endState);
 cbn[frontLineFields setLocs setLoc locals heap Nat.eqb hd tl];assumption.
Qed.
Print Assumptions front_line_body_long.
End AguaLFrontLineBodyAbort.
