(** Exact pinned safety/quotient string classifier. Escape rejection,
    byte length and ordered ROM comparisons follow the original code. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontEscapeLoopCode
 AguaLFrontHasEscapeCode AguaLFrontMatchCode AguaLFrontMatchTotal.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontEscapeLoopCode
 AguaLFrontHasEscapeCode AguaLFrontMatchCode AguaLFrontMatchTotal.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclStringCode.
Definition declarationLiteralBytes:list byte:=map B [115;97;102;101;116;121;112;101;99;116;111;114;108;105;102;116;105;110;100].
Definition declStringCodeBody:=(AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Ult (AguaL.Len8 243%nat) (AguaL.Var 0%nat)) (AguaL.Return [(AguaL.Const (W 0%Z))]) AguaL.Skip) (AguaL.Seq (AguaL.Call [3%nat] "has_escape" [(AguaL.Var 0%nat);(AguaL.Var 1%nat)]) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Ne (AguaL.Var 3%nat) (AguaL.Const (W 0%Z))) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Eq (AguaL.Var 2%nat) (AguaL.Const (W 54%Z))) (AguaL.Return [(AguaL.Const (W 2%Z))]) AguaL.Skip) (AguaL.Return [(AguaL.Const (W 5%Z))])) AguaL.Skip) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Eq (AguaL.Var 2%nat) (AguaL.Const (W 54%Z))) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Eq (AguaL.Binary X64CompilerBin.BSub (AguaL.Var 1%nat) (AguaL.Var 0%nat)) (AguaL.Const (W 4%Z))) (AguaL.Seq (AguaL.Call [4%nat] "match_dlit" [(AguaL.Var 0%nat);(AguaL.Const (W 0%Z));(AguaL.Const (W 4%Z))]) (AguaL.Ite (AguaL.Compare AguaL.Ne (AguaL.Var 4%nat) (AguaL.Const (W 0%Z))) (AguaL.Return [(AguaL.Const (W 1%Z))]) AguaL.Skip)) AguaL.Skip) (AguaL.Return [(AguaL.Const (W 0%Z))])) AguaL.Skip) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Eq (AguaL.Binary X64CompilerBin.BSub (AguaL.Var 1%nat) (AguaL.Var 0%nat)) (AguaL.Const (W 4%Z))) (AguaL.Seq (AguaL.Call [4%nat] "match_dlit" [(AguaL.Var 0%nat);(AguaL.Const (W 4%Z));(AguaL.Const (W 4%Z))]) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Ne (AguaL.Var 4%nat) (AguaL.Const (W 0%Z))) (AguaL.Return [(AguaL.Const (W 1%Z))]) AguaL.Skip) (AguaL.Seq (AguaL.Call [4%nat] "match_dlit" [(AguaL.Var 0%nat);(AguaL.Const (W 8%Z));(AguaL.Const (W 4%Z))]) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Ne (AguaL.Var 4%nat) (AguaL.Const (W 0%Z))) (AguaL.Return [(AguaL.Const (W 2%Z))]) AguaL.Skip) (AguaL.Seq (AguaL.Call [4%nat] "match_dlit" [(AguaL.Var 0%nat);(AguaL.Const (W 12%Z));(AguaL.Const (W 4%Z))]) (AguaL.Ite (AguaL.Compare AguaL.Ne (AguaL.Var 4%nat) (AguaL.Const (W 0%Z))) (AguaL.Return [(AguaL.Const (W 3%Z))]) AguaL.Skip)))))) AguaL.Skip) (AguaL.Seq (AguaL.Ite (AguaL.Compare AguaL.Eq (AguaL.Binary X64CompilerBin.BSub (AguaL.Var 1%nat) (AguaL.Var 0%nat)) (AguaL.Const (W 3%Z))) (AguaL.Seq (AguaL.Call [4%nat] "match_dlit" [(AguaL.Var 0%nat);(AguaL.Const (W 16%Z));(AguaL.Const (W 3%Z))]) (AguaL.Ite (AguaL.Compare AguaL.Ne (AguaL.Var 4%nat) (AguaL.Const (W 0%Z))) (AguaL.Return [(AguaL.Const (W 4%Z))]) AguaL.Skip)) AguaL.Skip) (AguaL.Return [(AguaL.Const (W 0%Z))]))))))).
Definition exactDeclStringCode:=FunDecl 3%nat 5%nat declStringCodeBody.
Definition declStringCodeValue m classes table index ending key:=
 if U(len8 m 243)<?U index then W 0 else
 if negb(eqb(hasEscapeValue m classes index ending)(W 0))then if eqb key(W 54)then W 2 else W 5 else
 if eqb key(W 54)then
  if eqb(sub ending index)(W 4)then
   if negb(eqb(matchValue m table index(W 0)(W 4)(W 0))(W 0))then W 1 else W 0
  else W 0
 else if eqb(sub ending index)(W 4)then
  if negb(eqb(matchValue m table index(W 4)(W 4)(W 0))(W 0))then W 1 else
  if negb(eqb(matchValue m table index(W 8)(W 4)(W 0))(W 0))then W 2 else
  if negb(eqb(matchValue m table index(W 12)(W 4)(W 0))(W 0))then W 3 else
  if eqb(sub ending index)(W 3)then
   if negb(eqb(matchValue m table index(W 16)(W 3)(W 0))(W 0))then W 4 else W 0
  else W 0
 else if eqb(sub ending index)(W 3)then
  if negb(eqb(matchValue m table index(W 16)(W 3)(W 0))(W 0))then W 4 else W 0
 else W 0.
End AguaLFrontDeclStringCode.
