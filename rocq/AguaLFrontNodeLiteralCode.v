(** Exact natural/string literal node control: real pool construction, both
    original physical slice guards, interning and returned handle projection. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNodeLiteralCode.
Definition nodeLiteralTier:=Binary BShr(Var 2)(Const(W 40)).
Definition nodeLiteralIndex:=Binary BSub(Var 2)(Binary BShl nodeLiteralTier(Const(W 40))).
Definition nodeLiteralFinish internName:=
 Seq(Ite(Compare Ult(Len64T 0 nodeLiteralTier)nodeLiteralIndex)(Stop(Const(W 0)))Skip)
 (Seq(Ite(Compare Ult(Binary BSub(Len64T 0 nodeLiteralTier)nodeLiteralIndex)(Var 3))(Stop(Const(W 0)))Skip)
 (Seq(Call[4%nat]internName[Var 2;Var 3])(Return[Var 4]))).
Definition nodeLiteralCalls putName internName:=Seq(Call[2%nat;3%nat]putName[Var 0;Var 1])(nodeLiteralFinish internName).
Definition nodeLiteralBody(stringKind:bool)putName internName:=
 if stringKind then Seq(Ite(Compare Eq(Var 0)(Const(W 0)))(Stop(Const(W 0)))Skip)(nodeLiteralCalls putName internName)
 else nodeLiteralCalls putName internName.
Definition exactNodeLiteral stringKind putName internName:=FunDecl 2 5(nodeLiteralBody stringKind putName internName).
End AguaLFrontNodeLiteralCode.
