(** Defined physical computation for ls_put, including both write guards,
    decimal sentinel rejection and the real dense/sparse level getter. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLArenaMemoLayout
 AguaLFrontIdValue AguaLFrontIdLookup AguaLFrontNumEndCode AguaLFrontReadNatValue.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaMemoLayout
 AguaLFrontIdValue AguaLFrontIdLookup AguaLFrontNumEndCode AguaLFrontReadNatValue.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUniversePutModel.
Inductive universePutTransition:=
 |UniversePutDone:word->mem->universePutTransition
 |UniversePutMore:word->word->mem->universePutTransition.
Definition universePutFinishModel m top count:=
 if bound(W 0)(words m(tier0 1))then Some(UniversePutDone count(set64 m(tier0 1)(W 0)(add top count)))else None.
Definition universePutAppendModel m tier index ending count value:=
 if U(len64 m(tierA 0 tier))<=?U(add index count)then None else
 if bound(add index count)(words m(tierA 0 tier))then
 Some(UniversePutMore ending(add count(W 1))(set64 m(tierA 0 tier)(add index count)value))else None.
Definition universePutNumberModel m top tier index cursor count:=
 let ending:=numEndValue m cursor in
 if U ending<=?U cursor then universePutFinishModel m top count else
 let id:=readNatValue m cursor ending in
 if eqb id(W 18446744073709551615)then None else
 match frontIdLookup 65(W 71)(MemoSchema 73(W 66))m id with
 |Some value=>universePutAppendModel m tier index ending count value|None=>None end.
Definition universePutNext m top tier index cursor count:=
 if U(len8 m 243)<=?U cursor then universePutFinishModel m top count else
 let c:=W(UB(getD(B 0)(bytes m 243)(U cursor)))in
 if eqb c(W 93)then universePutFinishModel m top count else
 if (U(W 48)<=?U c)&&(U c<=?U(W 57))then universePutNumberModel m top tier index cursor count
 else Some(UniversePutMore(add cursor(W 1))count m).
Fixpoint universePutFuel fuel m top tier index cursor count:=match fuel with
 |O=>None|Datatypes.S fuel=>match universePutNext m top tier index cursor count with
 |None=>None|Some(UniversePutDone count after)=>Some(count,after)
 |Some(UniversePutMore cursor count after)=>universePutFuel fuel after top tier index cursor count end end.
Definition universePutModel fuel m start:=let top:=poolTop m in
 if U(len64 m(tierA 0(poolTier top)))<?U(poolIndex top)then None else
 match universePutFuel fuel m top(poolTier top)(poolIndex top)(add start(W 1))(W 0)with
 |None=>None|Some(count,after)=>Some([top;count],after)end.
End AguaLFrontUniversePutModel.
