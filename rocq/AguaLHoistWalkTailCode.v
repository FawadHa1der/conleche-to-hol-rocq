(** Exact dispatch after the original hoist walk's visited-memo prefix. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaPackKey
 AguaLArenaLevelColumnCode AguaLArenaExprGraph AguaLArenaExprViewProjection AguaLHoistPairCode AguaLHoistPairTrace.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaPackKey
 AguaLArenaLevelColumnCode AguaLArenaExprGraph AguaLArenaExprViewProjection AguaLHoistPairCode AguaLHoistPairTrace.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistWalkTailCode.
Definition walkCheck counter:=Ite(Compare Ule(Ld64 1(Binary BAdd(Const(W counter))(Var 12)))(Var 13))(Stop(Const(W 0)))Skip.
Definition walkCallArm name:=Seq(Call[14%nat]name[Var 0;Var 1;Var 2;Var 3;Var 4;Var 5;Binary BSub(Var 6)(Const(W 1))])(Return[Var 14]).
Definition walkNarrowArm counter name:=Seq(walkCheck counter)(walkCallArm name).
Definition walkConstArm:=Seq(walkCheck 18)
 (Seq(Call[14%nat]"hoist_note"[Ld32H 18(Var 12)(Var 13)false;Var 1;Var 2;Var 3;Var 4;Var 5])(Return[Var 14])).
Definition walkAppArm:=Seq(Assign 13(pairIndexExpr true(Var 0)))(walkNarrowArm 4 "hoist_app").
Definition walkLeaf counter:=Seq(walkCheck counter)(Return[Var 5]).
Definition walkCase tag branch tail:=Seq(Ite(Compare Eq(Var 11)(Const(W tag)))branch Skip)tail.
Definition walkCases:=walkCase 3(walkConstArm)
 (walkCase 4(walkAppArm)
 (walkCase 5(walkNarrowArm 28 "hoist_lam")
 (walkCase 6(walkNarrowArm 30 "hoist_forall")
 (walkCase 7(walkNarrowArm 20 "hoist_let")
 (walkCase 9(walkNarrowArm 32 "hoist_proj")
 (walkCase 1(walkNarrowArm 26 "hoist_fvar")
 (walkCase 0(walkLeaf 22)
 (walkCase 2(walkLeaf 16)
 (walkCase 8(walkLeaf 2)
 (Stop(Const(W 0)))))))))))).
Definition walkTierCheck:=Ite(CAnd(Compare Ne(Var 12)(Const(W 0)))(Compare Eq(Ld64 1(Const(W 1)))(Const(W 0))))(Stop(Const(W 0)))Skip.
Definition walkTail table:=Seq(Assign 11(Ldc table(handleTagExpr(Var 0))))
 (Seq(Assign 12(handleTierExpr(Var 0)))(Seq(Assign 13(handleIndexExpr(Var 0)))(Seq walkTierCheck walkCases))).
Definition walkState table s:=setLoc(setLoc(setLoc s 11(handleTagWord table(locals s 0)))12(handleTierWord(locals s 0)))13(handleIndexWord(locals s 0)).
Definition branchCall p k name s signal final:=exists start returned last,
 heap start=heap s/\(forall i,(i<7)%nat->locals start i=locals s i)/\
 invoke p k name[locals s 0;locals s 1;locals s 2;locals s 3;locals s 4;locals s 5;sub(locals s 6)(W 1)]start=Ok(returned,last)/\
 signal=Returned[walkCount returned]/\final=setLoc last 14(walkCount returned).
Definition branchNote p k key s signal final:=exists start returned last,
 heap start=heap s/\(forall i,(i<7)%nat->locals start i=locals s i)/\
 invoke p k "hoist_note"[key;locals s 1;locals s 2;locals s 3;locals s 4;locals s 5]start=Ok(returned,last)/\
 signal=Returned[walkCount returned]/\final=setLoc last 14(walkCount returned).
Definition branchResult p k node s signal final:=match node with
 |NodeBvar _|NodeSort _|NodeLit _=>signal=Returned[locals s 5]/\heap final=heap s
 |NodeConst name _=>branchNote p k name s signal final
 |NodeFvar _ _=>branchCall p k "hoist_fvar" s signal final
 |NodeApp _ _=>branchCall p k "hoist_app" s signal final
 |NodeLam _ _=>branchCall p k "hoist_lam" s signal final
 |NodeForall _ _=>branchCall p k "hoist_forall" s signal final
 |NodeLet _ _ _=>branchCall p k "hoist_let" s signal final
 |NodeProj _ _ _=>branchCall p k "hoist_proj" s signal final
 end.
End AguaLHoistWalkTailCode.
