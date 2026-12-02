(** The original post-parser rejection branches are exact pure returns.
    Failed lexical input cannot execute a declaration/record application. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLFrontSkipCode AguaLFrontLineParsedRun AguaLFrontLineEndRun.
Import ListNotations X64Words AguaL AguaLFrontSkipCode AguaLFrontLineParsedRun AguaLFrontLineEndRun.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontLineRejectModel.
Definition recordsState readLine s:=setLocs s[9%nat;4%nat;5%nat;6%nat;7%nat;8%nat]
 (readLine(heap s)(add(locals s 3)(W 1))).
Local Opaque word byte U W add ld8 len8 skipValue.
Theorem zero_endpoint readLine p k declName recName exprName s:
 hd(W 0)(readLine(heap s)(add(locals s 3)(W 1)))=W 0->
 frontLineRecordsRun readLine p k declName recName exprName s=
 Ok(Returned[W 0;W 0],recordsState readLine s).
Proof.
 intro Endpoint;unfold frontLineRecordsRun,frontLineAfterRun;fold(recordsState readLine s).
 assert(First:locals(recordsState readLine s)9=W 0).
 { unfold recordsState;cbn[setLocs setLoc locals Nat.eqb];exact Endpoint. }
 rewrite First;change(U(W 0))with 0;reflexivity.
Qed.
Theorem trailing_input readLine p k declName recName exprName s value:
 let values:=readLine(heap s)(add(locals s 3)(W 1))in
 let endpoint:=hd(W 0)values in
 let stop:=skipValue(heap s)whitespaceClasses endpoint in
 U endpoint<>0->U stop<U(len8(heap s)243)->ld8(heap s)243 stop=Ok value->U value<>10->
 frontLineRecordsRun readLine p k declName recName exprName s=
 Ok(Returned[W 0;W 0],setLoc(recordsState readLine s)10 stop).
Proof.
 cbn beta zeta;intros Nonzero Inside Read NotNewline.
 unfold frontLineRecordsRun,frontLineAfterRun;fold(recordsState readLine s).
 assert(First:locals(recordsState readLine s)9=hd(W 0)(readLine(heap s)(add(locals s 3)(W 1)))).
 { unfold recordsState;cbn[setLocs setLoc locals Nat.eqb];reflexivity. }
 rewrite First,(proj2(Z.eqb_neq _ _)Nonzero).
 unfold frontLineEndRun;cbn[locals heap setLoc Nat.eqb].
 change(heap(recordsState readLine s))with(heap s).
 rewrite(proj2(Z.ltb_lt _ _)Inside),Read;cbn[bind].
 rewrite(proj2(Z.eqb_neq _ _)NotNewline);reflexivity.
Qed.
End AguaLFrontLineRejectModel.
Print Assumptions AguaLFrontLineRejectModel.zero_endpoint.
Print Assumptions AguaLFrontLineRejectModel.trailing_input.
