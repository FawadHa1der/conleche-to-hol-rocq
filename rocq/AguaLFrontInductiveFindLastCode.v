(** Original constructor lookup scans the physical name vector from its end,
    matching the source map's last-insertion-wins behavior. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveFindLastCode.
Definition indFindLastBody:=
 Seq(Ite(Compare Eq(Var 2)(Const(W 0)))(Return[Const(W 0);Const(W 0)])Skip)
 (Seq(Ite(Compare Eq(Ld64 71(Binary BSub(Binary BAdd(Var 0)(Var 2))(Const(W 1))))(Var 1))
 (Return[Const(W 1);Binary BSub(Var 2)(Const(W 1))])Skip)
 (Seq(Call[3%nat;4%nat]"ifl_find_last"[Var 0;Var 1;Binary BSub(Var 2)(Const(W 1))])(Return[Var 3;Var 4]))).
Definition exactIndFindLast:=FunDecl 3 5 indFindLastBody.
Inductive FindLast(m:mem)(base target:word):word->word->word->Prop:=
 |empty:forall count,eqb count(W 0)=true->FindLast m base target count(W 0)(W 0)
 |found:forall count,eqb count(W 0)=false->
   eqb(readWord m(tier0 71)(sub(add base count)(W 1)))target=true->
   FindLast m base target count(W 1)(sub count(W 1))
 |earlier:forall count flag index,eqb count(W 0)=false->
   eqb(readWord m(tier0 71)(sub(add base count)(W 1)))target=false->
   FindLast m base target(sub count(W 1))flag index->FindLast m base target count flag index.
End AguaLFrontInductiveFindLastCode.
