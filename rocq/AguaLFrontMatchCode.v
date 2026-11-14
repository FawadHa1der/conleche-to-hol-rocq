(** Shared exact code of emitted match_lit and match_word.  Only the constant
    byte table differs. Input reads are guarded, and ROM reads stay checked. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontByteIn.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontByteIn.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontMatchCode.
Definition matchRead := Ite(Compare Ult(Binary BAdd(Var 0)(Var 3))(Len8 243))
 (Assign 4(Ld8 243(Binary BAdd(Var 0)(Var 3))))(Assign 4(Const(W 0))).
Definition matchTest table := Seq
 (Ite(Compare Ne(Var 4)(Ldc table(Binary BAdd(Var 1)(Var 3))))(Return[Const(W 0)])Skip)
 (Assign 3(Binary BAdd(Var 3)(Const(W 1)))).
Definition matchBody table :=Seq matchRead(matchTest table).
Definition matchLoop table :=While(Compare Ult(Var 3)(Var 2))(matchBody table).
Definition exactMatch table :=FunDecl 3 5(Seq(matchLoop table)(Return[Const(W 1)])).
Definition matchByte m index offset:=frontByteAt m(len8 m 243)(add index offset).
Definition matchRom table offset cursor:=W(UB(getD(B 0)table(U(add offset cursor)))).
Definition matchEqual m table index offset cursor :=eqb(matchByte m index cursor)(matchRom table offset cursor).
Fixpoint matchFuel fuel m table index offset count cursor : option word :=match fuel with
 |O=>None
 |Datatypes.S fuel=>if U cursor<?U count then
   if matchEqual m table index offset cursor then matchFuel fuel m table index offset count(add cursor(W 1))
   else Some(W 0)
   else Some(W 1)end.
Definition matchReturn q :=match q with Returned values=>hd(W 0)values|_=>W 1 end.
End AguaLFrontMatchCode.
