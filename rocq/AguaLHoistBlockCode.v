(** Exact original block-member traversal: visit its type, conditionally
    visit recursor rules, then advance the stored pointer-vector index. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLHoistPairTrace.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLHoistPairTrace.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistBlockCode.
Definition blockRules rulesName:=Ite(Compare Eq(Ld64 68(Var 8))(Const(W 5)))
 (Call[4%nat]rulesName[Var 0;Var 1;Var 2;Var 3;Var 4;Ld64 68(Binary BAdd(Var 8)(Const(W 7)));Ld64 68(Binary BAdd(Var 8)(Const(W 8)));Const(W 0)])Skip.
Definition blockBody selfName walkName rulesName:=
 Seq(Ite(Compare Ule(Var 6)(Var 7))(Return[Var 4])Skip)
 (Seq(Assign 8(Ld64 68(Binary BAdd(Var 5)(Var 7))))
 (Seq(Call[4%nat]walkName[Ld64 68(Binary BAdd(Var 8)(Const(W 4)));Var 1;Var 0;Var 2;Var 3;Var 4;Const(W 4000000000)])
 (Seq(blockRules rulesName)
 (Seq(Call[9%nat]selfName[Var 0;Var 1;Var 2;Var 3;Var 4;Var 5;Var 6;Binary BAdd(Var 7)(Const(W 1))])(Return[Var 9]))))).
Definition exactBlockGo selfName walkName rulesName:=FunDecl 8 10(blockBody selfName walkName rulesName).
Definition blockPointer m base cursor:=readWord m(tier0 68)(add base cursor).
Definition memberType m pointer:=readWord m(tier0 68)(add pointer(W 4)).
Inductive RulePart p rulesName current index target stack pointer:word->mem->word->mem->Prop:=
 |skip count m:X64Words.eqb(readWord m(tier0 68)pointer)(W 5)=false->
   RulePart p rulesName current index target stack pointer count m count m
 |call count m fuel start returned after:
   X64Words.eqb(readWord m(tier0 68)pointer)(W 5)=true->heap start=m->
   invoke p(exec p fuel)rulesName[current;index;target;stack;count;
   readWord m(tier0 68)(add pointer(W 7));readWord m(tier0 68)(add pointer(W 8));W 0]start=Ok(returned,after)->
   RulePart p rulesName current index target stack pointer count m(walkCount returned)(heap after).
Inductive BlockRun p walkName rulesName current index target stack base bound:word->word->mem->word->mem->Prop:=
 |done cursor count m:U bound<=U cursor->BlockRun p walkName rulesName current index target stack base bound cursor count m count m
 |next cursor count m fuel start returned afterType afterCount afterRules finalCount final:
   U cursor<U bound->heap start=m->
   invoke p(exec p fuel)walkName[memberType m(blockPointer m base cursor);index;current;target;stack;count;W 4000000000]start=Ok(returned,afterType)->
   RulePart p rulesName current index target stack(blockPointer m base cursor)(walkCount returned)(heap afterType)afterCount afterRules->
   BlockRun p walkName rulesName current index target stack base bound(add cursor(W 1))afterCount afterRules finalCount final->
   BlockRun p walkName rulesName current index target stack base bound cursor count m finalCount final.
End AguaLHoistBlockCode.
