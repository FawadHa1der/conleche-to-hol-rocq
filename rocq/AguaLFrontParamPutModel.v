(** Defined lp_put computation, with actual array bounds, modular arithmetic,
    decimal sentinel rejection and the concrete dense/sparse name getter. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemoLayout
 AguaLFrontIdValue AguaLFrontIdLookup AguaLFrontNumEndCode AguaLFrontReadNatValue.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout
 AguaLFrontIdValue AguaLFrontIdLookup AguaLFrontNumEndCode AguaLFrontReadNatValue.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontParamPutModel.
Inductive paramPutTransition:=
 |ParamPutDone:word->mem->paramPutTransition
 |ParamPutMore:word->word->mem->paramPutTransition.
Definition paramPutFinishModel m base count:=
 if bound(W 0)(words m(tier0 68))then Some(ParamPutDone count(set64 m(tier0 68)(W 0)(add base count)))else None.
Definition paramPutAppendModel m base ending count value:=
 let index:=add(add(W 1)base)count in
 if U(len64 m(tier0 68))<=?U index then None else
 if bound index(words m(tier0 68))then
 Some(ParamPutMore ending(add count(W 1))(set64 m(tier0 68)index value))else None.
Definition paramPutNumberModel m base cursor count:=
 let ending:=numEndValue m cursor in
 if U ending<=?U cursor then paramPutFinishModel m base count else
 let id:=readNatValue m cursor ending in
 if eqb id(W 18446744073709551615)then None else
 match frontIdLookup 64(W 70)(MemoSchema 72(W 64))m id with
 |Some value=>paramPutAppendModel m base ending count value|None=>None end.
Definition paramPutNext m base cursor count:=
 if U(len8 m 243)<=?U cursor then paramPutFinishModel m base count else
 let c:=W(UB(getD(B 0)(bytes m 243)(U cursor)))in
 if eqb c(W 93)then paramPutFinishModel m base count else
 if (U(W 48)<=?U c)&&(U c<=?U(W 57))then paramPutNumberModel m base cursor count
 else Some(ParamPutMore(add cursor(W 1))count m).
Fixpoint paramPutFuel fuel m base cursor count:=match fuel with
 |O=>None|Datatypes.S fuel=>match paramPutNext m base cursor count with
 |None=>None|Some(ParamPutDone count after)=>Some(count,after)
 |Some(ParamPutMore cursor count after)=>paramPutFuel fuel after base cursor count end end.
Definition paramPutModel fuel m start:=
 if eqb(len64 m(tier0 68))(W 0)then None else
 match ld64 m(tier0 68)(W 0)with Error _=>None|Ok base=>
 match paramPutFuel fuel m base(add start(W 1))(W 0)with
 |None=>None|Some(count,after)=>Some([base;count],after)end end.
End AguaLFrontParamPutModel.
