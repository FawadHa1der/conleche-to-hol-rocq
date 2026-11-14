(** Exact validating unescape syntax: each raw run is checked by the real
    utf8_valid call, and each Unicode continuation by u_next. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontByteIn
  AguaLFrontHexModel AguaLFrontUtf8CharModel AguaLFrontUtf8ValidCode AguaLFrontUNextCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontByteIn
  AguaLFrontHexModel AguaLFrontUtf8CharModel AguaLFrontUtf8ValidCode AguaLFrontUNextCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUnescapeCode.
Definition unescapeAt n:=Binary BAdd(Var 0)(Const(W n)).
Definition unescapeSimple:=
  COr(Compare Eq(Var 4)(Const(W 34)))(COr(Compare Eq(Var 4)(Const(W 92)))
  (COr(Compare Eq(Var 4)(Const(W 47)))(COr(Compare Eq(Var 4)(Const(W 98)))
  (COr(Compare Eq(Var 4)(Const(W 102)))(COr(Compare Eq(Var 4)(Const(W 110)))
  (COr(Compare Eq(Var 4)(Const(W 114)))(Compare Eq(Var 4)(Const(W 116))))))))).
Definition unescapeDecision hexName nextName:=
  Ite unescapeSimple(Assign 0(unescapeAt 2))
    (Seq(Ite(Compare Ne(Var 4)(Const(W 117)))(Return[Const(W 0)])Skip)
    (Seq(Call[5%nat;6%nat]hexName[unescapeAt 2;Var 1])
    (Seq(Ite(Compare Eq(Var 5)(Const(W 0)))(Return[Const(W 0)])Skip)
      (Call[0%nat]nextName[Var 0;Var 1;Var 6])))).
Definition unescapeDecode byteName hexName nextName:=
  Seq(Call[4%nat]byteName[unescapeAt 1;Var 1])(unescapeDecision hexName nextName).
Definition unescapeSlash validName byteName hexName nextName:=
  Seq(Call[5%nat]validName[Var 2;Var 0])
  (Seq(Ite(Compare Eq(Var 5)(Const(W 0)))(Return[Const(W 0)])Skip)
  (Seq(Call[4%nat]byteName[unescapeAt 1;Var 1])
    (Seq(unescapeDecision hexName nextName)(Assign 2(Var 0))))).
Definition unescapeIteration validName byteName hexName nextName:=
  Seq(Assign 3(Ld8 243(Var 0)))
  (Ite(Compare Ne(Var 3)(Const(W 92)))(Assign 0(unescapeAt 1))
    (unescapeSlash validName byteName hexName nextName)).
Definition unescapeGuard:=CAnd(Compare Ult(Var 0)(Len8 243))(Compare Ult(Var 0)(Var 1)).
Definition unescapeLoop validName byteName hexName nextName:=
  While unescapeGuard(unescapeIteration validName byteName hexName nextName).
Definition unescapeBody validName byteName hexName nextName:=
  Seq(Assign 2(Var 0))
  (Seq(unescapeLoop validName byteName hexName nextName)
  (Seq(Call[5%nat]validName[Var 2;Var 1])(Return[Var 5]))).
Definition exactUnescape validName byteName hexName nextName:=
  FunDecl 2 7(unescapeBody validName byteName hexName nextName).
Definition unescapeSimpleModel d:=eqb d(W 34)||(eqb d(W 92)||(eqb d(W 47)||(eqb d(W 98)||
  (eqb d(W 102)||(eqb d(W 110)||(eqb d(W 114)||eqb d(W 116))))))).
Definition unescapeDecodeModel m ending index:=
  let d:=frontByteAt m ending(add index(W 1))in
  if unescapeSimpleModel d then Some(add index(W 2))else
  if eqb d(W 117)then match frontHex4Model m ending(add index(W 2))with
    |Some high=>Some(uNextModel m ending index high)|None=>None end
  else None.
Inductive unescapeResult:=UnescapeBad|UnescapeNext:word->word->unescapeResult.
Definition unescapeSlashModel fuel m classes index start ending:=
  match utf8ValidModel fuel m classes start index with
  |None=>None|Some valid=>Some(if eqb valid(W 0)then UnescapeBad else
    match unescapeDecodeModel m ending index with
    |None=>UnescapeBad|Some next=>UnescapeNext next next end)end.
Definition unescapeIterationModel fuel m classes index start ending:=
  if eqb(utf8InputByte m index)(W 92)then unescapeSlashModel fuel m classes index start ending
  else Some(UnescapeNext(add index(W 1))start).
Inductive unescapeLoopResult:=UnescapeRejected|UnescapeEnd:word->word->unescapeLoopResult.
Fixpoint unescapeLoopModel fuel m classes index start ending:=match fuel with
  |O=>None|Datatypes.S fuel=>
    if(U index<?U(len8 m 243))&&(U index<?U ending)then
      match unescapeIterationModel fuel m classes index start ending with
      |None=>None|Some UnescapeBad=>Some UnescapeRejected
      |Some(UnescapeNext next run)=>unescapeLoopModel fuel m classes next run ending end
    else Some(UnescapeEnd index start)end.
Definition unescapeModel fuel m classes index ending:=match fuel with
  |O=>None|Datatypes.S fuel=>
    match unescapeLoopModel(Datatypes.S fuel)m classes index index ending with
    |None=>None|Some UnescapeRejected=>Some(W 0)
    |Some(UnescapeEnd _ start)=>utf8ValidModel fuel m classes start ending end end.
End AguaLFrontUnescapeCode.
