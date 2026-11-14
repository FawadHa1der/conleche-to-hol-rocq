(** Exact optimized utf8_valid loop: scan ASCII bytes, call the real
    character decoder, reject a zero length, and advance by its result. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontEscapeRun AguaLFrontUtf8CharModel.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontEscapeRun AguaLFrontUtf8CharModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUtf8ValidCode.
Definition asciiClasses:=map(fun n=>if Nat.ltb n 128 then B 0 else B 1)(seq 0 256).
Definition utf8ValidTail charName:=Ite(Compare Ult(Var 0)(Var 1))
  (Seq(Call[2%nat;3%nat]charName[Var 0;Var 1])
  (Seq(Ite(Compare Eq(Var 3)(Const(W 0)))(Return[Const(W 0)])Skip)
    (Assign 0(Binary BAdd(Var 0)(Var 3)))))Skip.
Definition utf8ValidIteration classes charName:=Seq(Scan8 0(ArrBytes 243)(Var 0)(Var 1)classes)(utf8ValidTail charName).
Definition utf8ValidLoop classes charName:=While(Compare Ult(Var 0)(Var 1))(utf8ValidIteration classes charName).
Definition utf8ValidBody classes charName:=Seq(utf8ValidLoop classes charName)(Return[Const(W 1)]).
Definition exactUtf8Valid classes charName:=FunDecl 2 4(utf8ValidBody classes charName).
Inductive validResult:=ValidDone:word->validResult|ValidNext:word->validResult.
Definition utf8ValidTailModel m index ending:=if U index<?U ending then
  let pair:=utf8CharModel m index ending in if eqb(snd pair)(W 0)then ValidDone(W 0)else ValidNext(add index(snd pair))
  else ValidNext index.
Definition utf8ValidStepModel m classes index ending:=utf8ValidTailModel m(escapeScan m classes ending index)ending.
Fixpoint utf8ValidModel fuel m classes index ending:=match fuel with
 |O=>None|Datatypes.S fuel=>if U index<?U ending then
    match utf8ValidStepModel m classes index ending with ValidDone value=>Some value
    |ValidNext next=>utf8ValidModel fuel m classes next ending end
  else Some(W 1)end.
End AguaLFrontUtf8ValidCode.
