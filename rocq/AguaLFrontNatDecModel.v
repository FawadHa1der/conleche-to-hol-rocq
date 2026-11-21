(** Checked state computation for nat_dec. Decimal chunks and multiply/add
    are the already proved actual child computations, without invocation oracles. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaPool AguaLFrontDecChunkModel AguaLFrontNatMadModel.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLFrontDecChunkModel AguaLFrontNatMadModel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontNatDecModel.
Definition natDecChunkLength cursor ending:=let remaining:=sub ending cursor in
 if U(W 19)<?U remaining then W 19 else remaining.
Definition natDecAppendModel m tier base count carry:=
 if eqb carry(W 0)then Some(count,m)else
 if U(len64 m(tierA 0 tier))<=?U(add base count)then None else
 if bound(add base count)(words m(tierA 0 tier))then
 Some(add count(W 1),set64 m(tierA 0 tier)(add base count)carry)else None.
Definition natDecCalculateModel fuel m offset count cursor size tier base:=
 match decChunkModel fuel m cursor size(W 0)(W 0)(W 1)with
 |None=>None|Some(value,power)=>
 match natMadModel fuel m offset count power value(W 0)(poolTier offset)(poolIndex offset)with
 |None=>None|Some(carry,after)=>
 match natDecAppendModel after tier base count carry with
 |None=>None|Some(next,final)=>Some(next,add cursor size,final)end end end.
Definition natDecNext fuel m offset count cursor ending tier base:=
 natDecCalculateModel fuel m offset count cursor(natDecChunkLength cursor ending)tier base.
Fixpoint natDecLoopModel fuel m offset count cursor ending tier base:=match fuel with
 |O=>None|Datatypes.S fuel=>if U cursor<?U ending then
 match natDecNext fuel m offset count cursor ending tier base with
 |None=>None|Some(next,cursor',after)=>natDecLoopModel fuel after offset next cursor' ending tier base end
 else Some(count,m)end.
Definition natDecFinishModel m offset count:=if bound(W 0)(words m(tier0 1))then
 Some(set64 m(tier0 1)(W 0)(add offset count))else None.
Definition natDecModel fuel m start ending:=
 match getZ(words m(tier0 1))(U(W 0))with
 |None=>None|Some offset=>
 if U(len64 m(tierA 0(poolTier offset)))<?U(poolIndex offset)then None else
 match natDecLoopModel fuel m offset(W 0)start ending(poolTier offset)(poolIndex offset)with
 |None=>None|Some(count,after)=>match natDecFinishModel after offset count with
 |None=>None|Some final=>Some([offset;count],final)end end end.
End AguaLFrontNatDecModel.
