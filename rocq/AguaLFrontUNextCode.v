(** Exact u_next validator helper. It consumes a paired low surrogate
    only when the real bounded lookahead and hexadecimal read accept it. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontByteIn AguaLFrontHexModel.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontByteIn AguaLFrontHexModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUNextCode.
Definition uNextAt n:=Binary BAdd(Var 0)(Const(W n)).
Definition uNextAfter6 n:=Binary BAdd(uNextAt 6)(Const(W n)).
Definition uNextBody byteName hexName:=
  Seq(Ite(COr(Compare Ult(Var 2)(Const(W 55296)))(Compare Ule(Const(W 57344))(Var 2)))
    (Return[uNextAt 6])Skip)
  (Seq(Ite(Compare Ule(Const(W 56320))(Var 2))(Return[uNextAt 6])Skip)
  (Seq(Call[3%nat]byteName[uNextAt 6;Var 1])
  (Seq(Call[4%nat]byteName[uNextAfter6 1;Var 1])
  (Seq(Call[5%nat]byteName[uNextAfter6 2;Var 1])
  (Seq(Ite(CAnd(Compare Eq(Var 3)(Const(W 92)))
    (CAnd(Compare Eq(Var 4)(Const(W 117)))
      (COr(Compare Eq(Var 5)(Const(W 100)))(Compare Eq(Var 5)(Const(W 68))))))
    (Seq(Call[6%nat;7%nat]hexName[uNextAfter6 3;Var 1])
      (Ite(CAnd(Compare Ne(Var 6)(Const(W 0)))(Compare Ule(Const(W 3072))(Var 7)))
        (Return[uNextAfter6 6])Skip))Skip)
    (Return[uNextAt 6])))))).
Definition exactUNext byteName hexName:=FunDecl 3 8(uNextBody byteName hexName).
Definition uNextModel m ending index high:=
  if(U high<?U(W 55296))||(U(W 57344)<=?U high)then add index(W 6)else
  if U(W 56320)<=?U high then add index(W 6)else
  if eqb(frontByteAt m ending(add index(W 6)))(W 92)&&
    (eqb(frontByteAt m ending(add(add index(W 6))(W 1)))(W 117)&&
    (eqb(frontByteAt m ending(add(add index(W 6))(W 2)))(W 100)||
      eqb(frontByteAt m ending(add(add index(W 6))(W 2)))(W 68)))then
    match frontHex3Model m ending(add(add index(W 6))(W 3))with
    |Some low=>if U(W 3072)<=?U low then add(add index(W 6))(W 6)else add index(W 6)
    |None=>add index(W 6)end
  else add index(W 6).
End AguaLFrontUNextCode.
