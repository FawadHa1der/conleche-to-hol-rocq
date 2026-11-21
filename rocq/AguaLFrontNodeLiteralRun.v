(** The original literal builder executes both child calls and both physical
    bounds checks. This equation retains every failure and caller restoration. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLCallReframe AguaLRestoreStep AguaLFrontNodeLiteralCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLCallReframe AguaLRestoreStep AguaLFrontNodeLiteralCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNodeLiteralRun.
Definition nodeLiteralTierValue offset:=evalBin BShr offset(W 40).
Definition nodeLiteralIndexValue offset:=evalBin BSub offset(evalBin BShl(nodeLiteralTierValue offset)(W 40)).
Definition nodeLiteralLimit m offset:=len64 m(tierA 0(nodeLiteralTierValue offset)).
Definition nodeLiteralAfterRun p k internName offset count s:=
 if U(nodeLiteralLimit(heap s)offset)<?U(nodeLiteralIndexValue offset)then Error(Aborted(W 0))else
 if U(evalBin BSub(nodeLiteralLimit(heap s)offset)(nodeLiteralIndexValue offset))<?U count then Error(Aborted(W 0))else
 firstCallResult(invoke p k internName[offset;count]s).
Definition nodeLiteralCallsRun p k putName internName a b s:=
 r<-invoke p k putName[a;b]s;;let '(values,after):=r in
 nodeLiteralAfterRun p k internName(hd(W 0)values)(hd(W 0)(tl values))after.
Definition nodeLiteralRun(stringKind:bool)p k putName internName a b s:=
 if stringKind then if eqb a(W 0)then Error(Aborted(W 0))else nodeLiteralCallsRun p k putName internName a b s
 else nodeLiteralCallsRun p k putName internName a b s.
Local Opaque word byte U W evalBin invoke exec.
Lemma node_literal_finish_run p k internName s ls offset count:
 ls 2%nat=offset->ls 3%nat=count->restoreStep p k(nodeLiteralFinish internName)s ls=nodeLiteralAfterRun p k internName offset count s.
Proof.
 intros Offset Count;unfold nodeLiteralFinish,nodeLiteralAfterRun.
 rewrite(restore_guard p k(Compare Ult(Len64T 0 nodeLiteralTier)nodeLiteralIndex)(W 0)
 (Seq(Ite(Compare Ult(Binary BSub(Len64T 0 nodeLiteralTier)nodeLiteralIndex)(Var 3))(Stop(Const(W 0)))Skip)
 (Seq(Call[4%nat]internName[Var 2;Var 3])(Return[Var 4])))s ls
 (U(nodeLiteralLimit(heap s)offset)<?U(nodeLiteralIndexValue offset)))
 by(cbn[evalC evalE evalCmp bind locals heap nodeLiteralTier nodeLiteralIndex];now rewrite Offset).
 destruct(U(nodeLiteralLimit(heap s)offset)<?U(nodeLiteralIndexValue offset));[reflexivity|].
 rewrite(restore_guard p k(Compare Ult(Binary BSub(Len64T 0 nodeLiteralTier)nodeLiteralIndex)(Var 3))(W 0)
 (Seq(Call[4%nat]internName[Var 2;Var 3])(Return[Var 4]))s ls
 (U(evalBin BSub(nodeLiteralLimit(heap s)offset)(nodeLiteralIndexValue offset))<?U count))
 by(cbn[evalC evalE evalCmp bind locals heap nodeLiteralTier nodeLiteralIndex];now rewrite Offset,Count).
 destruct(U(evalBin BSub(nodeLiteralLimit(heap s)offset)(nodeLiteralIndexValue offset))<?U count);[reflexivity|].
 apply restore_call_return;cbn[evalArgs evalE bind locals];now rewrite Offset,Count.
Qed.
Lemma node_literal_calls_run p k putName internName s a b:
 restoreStep p k(nodeLiteralCalls putName internName)s(localsInit[a;b])=nodeLiteralCallsRun p k putName internName a b s.
Proof.
 unfold nodeLiteralCalls,nodeLiteralCallsRun;rewrite(restore_call p k[2%nat;3%nat]putName[Var 0;Var 1](nodeLiteralFinish internName)s(localsInit[a;b])[a;b])by reflexivity.
 destruct(invoke p k putName[a;b]s)as[[values after]|error];cbn[bind];[|reflexivity].
 apply node_literal_finish_run;reflexivity.
Qed.
Theorem node_literal_run stringKind p fuel name putName internName s a b:
 lookup p name=Some(exactNodeLiteral stringKind putName internName)->
 invoke p(exec p(Datatypes.S fuel))name[a;b]s=nodeLiteralRun stringKind p(exec p fuel)putName internName a b s.
Proof.
 intro Lookup;unfold invoke at 1;rewrite Lookup.
 change(restoreStep p(exec p fuel)(nodeLiteralBody stringKind putName internName)s(localsInit[a;b])=nodeLiteralRun stringKind p(exec p fuel)putName internName a b s).
 unfold nodeLiteralBody,nodeLiteralRun;destruct stringKind;[|apply node_literal_calls_run].
 rewrite(restore_guard p(exec p fuel)(Compare Eq(Var 0)(Const(W 0)))(W 0)(nodeLiteralCalls putName internName)s(localsInit[a;b])(eqb a(W 0)))by reflexivity.
 destruct(eqb a(W 0));[reflexivity|apply node_literal_calls_run].
Qed.
End AguaLFrontNodeLiteralRun.
Print Assumptions AguaLFrontNodeLiteralRun.node_literal_run.
