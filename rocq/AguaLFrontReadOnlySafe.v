(** Structural read safety proves evaluation exists. Byte loads require an
    actual available byte, and Boolean safety follows the reached branch. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontReadOnlyExpr.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontReadOnlyExpr.
Set Implicit Arguments.
Module AguaLFrontReadOnlySafe.
Fixpoint ReadSafe e s:Prop:=match e with
 |Const _|Var _=>True
 |Binary _ a b=>ReadSafe a s/\ReadSafe b s
 |Ld8 a i=>ReadSafe i s/\exists v,getZ(bytes(heap s)a)(U(readExpr i s))=Some v
 |_=>False end.
Theorem read_expr_complete e s:ReadSafe e s ->evalE e s=Ok(readExpr e s).
Proof.
 induction e;cbn[ReadSafe evalE readExpr];intro Safe;try contradiction;try reflexivity.
 - destruct Safe as[A B];rewrite(IHe1 A);cbn[bind];rewrite(IHe2 B);reflexivity.
 - destruct Safe as[Index[value Byte]];rewrite(IHe Index);cbn[bind].
   unfold ld8,mapResult,checked,getD;rewrite Byte;reflexivity.
Qed.
Arguments read_expr_complete {e s} _.
Fixpoint CondSafe c s:Prop:=match c with
 |Compare _ a b=>ReadSafe a s/\ReadSafe b s
 |CAnd a b=>CondSafe a s/\(readCond a s=true ->CondSafe b s)
 |COr a b=>CondSafe a s/\(readCond a s=false ->CondSafe b s)
 |CNot a=>CondSafe a s end.
Theorem read_cond_complete c s:CondSafe c s ->evalC c s=Ok(readCond c s).
Proof.
 induction c;cbn[CondSafe evalC readCond];intro Safe.
 - destruct Safe as[A B];rewrite(read_expr_complete A);cbn[bind];rewrite(read_expr_complete B);reflexivity.
 - destruct Safe as[A B];rewrite(IHc1 A);cbn[bind];destruct(readCond c1 s)eqn:First;
   [apply IHc2;apply B;reflexivity|reflexivity].
 - destruct Safe as[A B];rewrite(IHc1 A);cbn[bind];destruct(readCond c1 s)eqn:First;
   [reflexivity|apply IHc2;apply B;reflexivity].
 - rewrite(IHc Safe);reflexivity.
Qed.
Arguments read_cond_complete {c s} _.
End AguaLFrontReadOnlySafe.
Print Assumptions AguaLFrontReadOnlySafe.read_cond_complete.
