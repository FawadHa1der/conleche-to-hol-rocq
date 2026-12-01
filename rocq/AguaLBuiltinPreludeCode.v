(** Literal built-in prelude order: parse the ROM, reject a failed line,
    retain its declaration count, then reset source IDs before user input. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL.
Import ListNotations X64Words AguaL.
Unset Implicit Arguments.
Module AguaLBuiltinPreludeCode.
Definition builtinPreludeTail resetName:=
 Seq(Ite(Compare Ne(Var 0)(Const(W 0)))(Stop(Const(W 0)))Skip)
 (Seq(St64 1(Const(W 240))(Ld64 67(Const(W 0))))
 (Seq(Call[1%nat]resetName[])(Return[Const(W 0)]))).
Definition builtinPreludeBody parseName resetName:=Seq(Call[0%nat]parseName[])(builtinPreludeTail resetName).
Definition exactBuiltinPrelude parseName resetName:=FunDecl 0 2(builtinPreludeBody parseName resetName).
Definition preludeMarkedState parsed values count:=
 setHeap(setLocs parsed[0%nat]values)(set64(heap parsed)(tier0 1)(W 240)count).
End AguaLBuiltinPreludeCode.
