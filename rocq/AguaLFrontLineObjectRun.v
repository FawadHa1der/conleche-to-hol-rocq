(** The complete actual front_line object path reduces to its real selected
    application call. Lexical facts refer to physical bytes and computed values. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontSkipCode AguaLFrontLineBodyAbort AguaLFrontLineInvokeAbort
 AguaLFrontLineApplyRun AguaLFrontLineEndRun AguaLFrontLineParsedRun AguaLFrontLineBodyRun
 AguaLFrontLineInvocationRun AguaLFrontLineSelectedRun AguaLFrontLineRecInvocation.
Import ListNotations X64Words AguaL AguaLFrontSkipCode AguaLFrontLineBodyAbort AguaLFrontLineInvokeAbort
 AguaLFrontLineApplyRun AguaLFrontLineEndRun AguaLFrontLineParsedRun AguaLFrontLineBodyRun
 AguaLFrontLineInvocationRun AguaLFrontLineSelectedRun AguaLFrontLineRecInvocation.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLineObjectRun.
Definition LineEndCursor m stop ending:=
 (U stop<U(len8 m 243)/\ld8 m 243 stop=Ok(W 10)/\ending=add stop(W 1))\/
 (U(len8 m 243)<=U stop/\ending=W 0).
Local Opaque word byte U W invoke exec skipValue lineRecValue ld8 len8 frontLineFinishRun.
Lemma front_line_after_restore p k declName recName exprName s ls start stop ending values:
 ls 3%nat=start->List.length values=6%nat->U(hd(W 0)values)<>0->
 skipValue(heap s)whitespaceClasses(hd(W 0)values)=stop->LineEndCursor(heap s)stop ending->
 (r<-frontLineAfterRun p k declName recName exprName
 (setLocs(State(heap s)ls)[9%nat;4%nat;5%nat;6%nat;7%nat;8%nat]values);;
 let '(signal,after):=r in Ok(retVal signal,State(heap after)(locals s)))=
 frontLineReturn ending(frontLineSelected p k declName recName exprName start values s).
Proof.
 intros Start Length Nonzero Last End.
 destruct values as[|j[|tag[|index[|a[|b[|c[|extra rest]]]]]]];cbn[List.length]in Length;try discriminate;clear Length.
 cbn[hd]in Nonzero,Last.
 unfold frontLineAfterRun;cbn[heap locals setLocs setLoc Nat.eqb hd tl].
 rewrite(proj2(Z.eqb_neq _ _)Nonzero),Last.
 unfold frontLineEndRun;cbn[heap locals setLoc Nat.eqb].
 destruct End as[[Before[Read Next]]|[Outside Next]];subst ending.
 - rewrite(proj2(Z.ltb_lt _ _)Before);cbn[bind];rewrite Read;cbn[bind].
   change(U(W 10)=?10)with true.
   eapply(front_line_finish_restore p k declName recName exprName s);cbn[setLoc locals Nat.eqb];first[reflexivity|exact Start].
 - rewrite(proj2(Z.ltb_ge _ _)Outside).
   eapply(front_line_finish_restore p k declName recName exprName s);cbn[setLoc locals Nat.eqb];first[reflexivity|exact Start].
Qed.
Theorem front_line_object_run readLine p k declName recName exprName cursor s start stop ending values:
 skipValue(heap s)whitespaceClasses cursor=start->
 U start<U(len8(heap s)243)->ld8(heap s)243 start=Ok(W 123)->
 readLine(heap s)(add start(W 1))=values->List.length values=6%nat->
 U(hd(W 0)values)<>0->skipValue(heap s)whitespaceClasses(hd(W 0)values)=stop->
 LineEndCursor(heap s)stop ending->
 frontLineRun readLine p k declName recName exprName cursor s=
 frontLineReturn ending(frontLineSelected p k declName recName exprName start values s).
Proof.
 intros Start Inside Brace Values Length Nonzero Last End.
 unfold frontLineRun,frontLineBodyRun,frontLineStartRun,frontLineStart,frontLineEntry.
 cbn[heap locals localsInit nth setLoc Nat.eqb];rewrite Start.
 rewrite(proj2(Z.ltb_lt _ _)Inside);cbn[bind];rewrite Brace;cbn[bind].
 change(U(W 123)=?10)with false;change(U(W 123)=?123)with true;cbn beta iota.
 unfold frontLineRecordsRun;cbn[heap locals setLoc Nat.eqb];rewrite Values.
 eapply(front_line_after_restore p k declName recName exprName s)with(stop:=stop);cbn[setLoc locals Nat.eqb];first[reflexivity|exact Length|exact Nonzero|exact Last|exact End].
Qed.
End AguaLFrontLineObjectRun.
Print Assumptions AguaLFrontLineObjectRun.front_line_object_run.
