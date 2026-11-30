(** Literal original installation loops and their enclosing block installer. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveInstallCode.
Definition installVectorNext fn:=Seq(Call[5%nat]fn[Var 0;Var 1;Var 2;Binary BAdd(Var 3)(Const(W 1))])(Return[Const(W 0)]).
Definition installVectorStore fn:=Seq(St64 68(Binary BAdd(Var 0)(Var 3))(Var 4))(installVectorNext fn).
Definition installVectorElement fn helper pointer:=Seq(Call[4%nat]helper[pointer])(installVectorStore fn).
Definition installVectorBody fn helper pointer:=Seq(Ite(Compare Ule(Var 2)(Var 3))(Return[Const(W 0)])Skip)(installVectorElement fn helper pointer).
Definition installRecordAddress:=Binary BAdd(Var 1)(Binary BMul(Const(W 11))(Var 3)).
Definition installCtorAddress:=Ld64 71(Binary BAdd(Var 1)(Var 3)).
Definition exactInstTypes:=FunDecl 4 6(installVectorBody "inst_types" "ind_type" installRecordAddress).
Definition exactInstCtors:=FunDecl 4 6(installVectorBody "inst_ctors" "ind_ctor" installCtorAddress).
Definition exactInstRecs:=FunDecl 4 6(installVectorBody "inst_recs" "ind_rec" installRecordAddress).
Definition installBlockCount:=Binary BAdd(Binary BAdd(Var 1)(Var 3))(Var 5).
Definition installIndPush:=Seq(Call[8%nat]"decl_push"[Const(W 6);Const(W 0);Var 7;installBlockCount;Var 6;Const(W 0);Const(W 0);Const(W 0)])(Return[Const(W 0)]).
Definition installIndRecs:=Seq(Call[8%nat]"inst_recs"[Binary BAdd(Binary BAdd(Var 7)(Var 1))(Var 3);Var 4;Var 5;Const(W 0)])installIndPush.
Definition installIndCtors:=Seq(Call[8%nat]"inst_ctors"[Binary BAdd(Var 7)(Var 1);Var 2;Var 3;Const(W 0)])installIndRecs.
Definition installIndTypes:=Seq(Call[8%nat]"inst_types"[Var 7;Var 0;Var 1;Const(W 0)])installIndCtors.
Definition installIndAllocate:=Seq(Call[7%nat]"dind_alloc"[installBlockCount])installIndTypes.
Definition installIndCountGuard:=COr(Compare Ule(Const(W 4294967296))(Var 1))(COr(Compare Ule(Const(W 4294967296))(Var 3))(Compare Ule(Const(W 4294967296))(Var 5))).
Definition installIndBody:=Seq(Ite installIndCountGuard(Stop(Const(W 564)))Skip)installIndAllocate.
Definition exactInstallInd:=FunDecl 7 9 installIndBody.
End AguaLFrontInductiveInstallCode.
