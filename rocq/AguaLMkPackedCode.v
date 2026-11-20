(** Exact common outer body of the pinned mk_app/mk_lam/mk_forall wrappers.
    Their distinct metadata statements remain literal source parameters. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Unset Implicit Arguments.
Module AguaLMkPackedCode.
Definition mkPackedCounts first second:=Binary BAdd(Ld64 1(Const first))(Ld64 1(Const second)).
Definition mkPackedGuard:=Ite(Compare Ne(Binary BShr(Binary BOr(Var 0)(Var 1))(Const(W 32)))(Const(W 0)))
 (Stop(Const(W 0)))Skip.
Definition mkPackedTail first second update:=
 Seq(Ite(Compare Ne(mkPackedCounts first second)(Var 4))update Skip)(Return[Var 5]).
Definition mkPackedBody internName first second update:=Seq mkPackedGuard
 (Seq(Assign 4(mkPackedCounts first second))(Seq(Call[5%nat]internName[Var 0;Var 1])(mkPackedTail first second update))).
Definition exactMkPacked internName first second update:=FunDecl 2 12(mkPackedBody internName first second update).
Theorem mk_packed_guard_normal p k s r final:step p k mkPackedGuard s=Ok(r,final)->r=Normal /\final=s.
Proof.
 unfold mkPackedGuard;cbn[step evalC evalCmp evalE bind].
 destruct(eqb(evalBin BShr(evalBin BOr(locals s 0)(locals s 1))(W 32))(W 0));cbn[negb step evalE];intro Run;[|discriminate].
 injection Run as Signal State;subst r final;split;reflexivity.
Qed.
Lemma step_sequence p k a b s:step p k(Seq a b)s=
 (result<-step p k a s;;let '(signal,after):=result in match signal with Normal=>step p k b after|_=>Ok(signal,after)end).
Proof. reflexivity. Qed.
End AguaLMkPackedCode.
