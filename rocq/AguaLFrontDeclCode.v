(** The exact common command shape of the emitted declaration validators.
    Reader cases retain their real result registers and progress checks. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontByteGuard.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontByteGuard.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclCode.
Inductive DeclReader:=SlotReader(name:string)|BoolReader(name:string)|ListReader(name:string)|EndReader(name:string).
Definition declReaderName r:=match r with SlotReader n|BoolReader n|ListReader n|EndReader n=>n end.
Definition declReaderSlots r:=match r with BoolReader _=>[8%nat;9%nat;7%nat]|ListReader _=>[7%nat;9%nat]|_=>[7%nat]end.
Definition declReaderArgs r:=match r with SlotReader _=>[Var 4;Var 6]|_=>[Var 6]end.
Definition declReaderFlag r:=match r with BoolReader _=>8%nat|_=>7%nat end.
Definition declReaderProgress r:=match r with SlotReader _=>false|_=>true end.
Record DeclField:=Field{declKey:Z;declBit:Z;declReader:DeclReader}.
Definition declFail:=Return[Const(W 0)].
Definition declSet bit:=Assign 2(Binary BOr(Var 2)(Const(W bit))).
Definition declReadTail r bit:=Seq(Ite(Compare Eq(Var(declReaderFlag r))(Const(W 0)))declFail Skip)
 (if declReaderProgress r then Seq(Ite(Compare Ule(Var 7)(Var 4))declFail Skip)(declSet bit)else declSet bit).
Definition declField f:=Seq(Ite(Compare Ne(Binary BAnd(Var 2)(Const(W(declBit f))))(Const(W 0)))declFail Skip)
 (Seq(Call(declReaderSlots(declReader f))(declReaderName(declReader f))(declReaderArgs(declReader f)))
 (declReadTail(declReader f)(declBit f))).
Fixpoint declFields fields:=match fields with []=>declFail|f::rest=>
 Ite(Compare Eq(Var 5)(Const(W(declKey f))))(declField f)(declFields rest)end.
Definition declClose required:=Seq
 (Ite(CAnd(Compare Ne(Var 1)(Const(W 0)))(Compare Ne(Var 2)(Const(W 0))))declFail Skip)
 (Seq(Ite(Compare Ne(Binary BAnd(Var 2)(Const(W required)))(Const(W required)))declFail Skip)
 (Return[Binary BAdd(Var 4)(Const(W 1))])).
Definition declContinue fields:=Seq(declFields fields)(Seq(Assign 0(Var 7))(Assign 1(Const(W 0)))).
Definition declAfter fields required:=Seq(Ite(Compare Eq(Var 3)(Const(W 0)))declFail Skip)
 (Seq(Ite(Compare Eq(Var 3)(Const(W 1)))(declClose required)Skip)(declContinue fields)).
Definition declIteration memberName fields required:=Seq
 (Call[3%nat;4%nat;1%nat;5%nat;6%nat]memberName[Var 0;Var 1])(declAfter fields required).
Definition declLoop memberName fields required:=While(Compare Eq(Const(W 0))(Const(W 0)))
 (declIteration memberName fields required).
Definition declBody memberName fields required:=Seq(Ite(byteGuard 0(W 123))
 (Seq(Assign 0(Binary BAdd(Var 0)(Const(W 1))))
 (Seq(Assign 1(Const(W 1)))(declLoop memberName fields required)))Skip)declFail.
Definition exactDecl memberName fields required:=FunDecl 1 10(declBody memberName fields required).
End AguaLFrontDeclCode.
