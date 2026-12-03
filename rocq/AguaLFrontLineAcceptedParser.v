(** Reverse lexical evidence from an accepted actual post-parser branch.
    This does not assume any successful application call or source parse. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontSkipCode AguaLFrontLineParsedRun
 AguaLFrontLineEndRun AguaLFrontLineObjectRun AguaLFrontLineApplyRun.
Import ListNotations X64Words AguaL AguaLFrontSkipCode AguaLFrontLineParsedRun
 AguaLFrontLineEndRun AguaLFrontLineObjectRun AguaLFrontLineApplyRun.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLineAcceptedParser.
Local Opaque word byte U W ld8 len8 skipValue frontLineFinishRun.
Theorem accepted_after p k declName recName exprName s signal final:
 frontLineAfterRun p k declName recName exprName s=Ok(signal,final)->
 retVal signal<>[W 0;W 0]->
 U(locals s 9)<>0/\exists ending,
 LineEndCursor(heap s)(skipValue(heap s)whitespaceClasses(locals s 9))ending.
Proof.
 intros Run Accepted;unfold frontLineAfterRun in Run.
 destruct(U(locals s 9)=?0)eqn:Nonzero.
 - injection Run as Signal Final;subst signal final;contradiction.
 - split;[apply Z.eqb_neq;exact Nonzero|].
   unfold frontLineEndRun in Run;cbn[heap locals setLoc Nat.eqb]in Run.
   set(stop:=skipValue(heap s)whitespaceClasses(locals s 9))in *.
   destruct(U stop<?U(len8(heap s)243))eqn:Inside.
   + destruct(ld8(heap s)243 stop)as[value|error]eqn:Read;cbn[bind]in Run;[|discriminate].
     destruct(U value=?10)eqn:Newline.
     * exists(add stop(W 1));left;split;[apply Z.ltb_lt;exact Inside|split;[|reflexivity]].
       assert(Value:value=W 10).
       { apply Z.eqb_eq in Newline;rewrite <-(W_U value);rewrite Newline;reflexivity. }
       rewrite Value in Read;exact Read.
     * injection Run as Signal Final;subst signal final;contradiction.
   + exists(W 0);right;split;[apply Z.ltb_ge;exact Inside|reflexivity].
Qed.
End AguaLFrontLineAcceptedParser.
Print Assumptions AguaLFrontLineAcceptedParser.accepted_after.
