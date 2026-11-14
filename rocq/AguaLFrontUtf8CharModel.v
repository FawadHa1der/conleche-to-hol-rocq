(** Fixed-width word model of the actual utf8_char decoder. Its partial
    reads are connected to successful execution separately. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUtf8CharModel.
Definition utf8InputByte m index:=W(UB(getD(B 0)(bytes m 243)(U index))).
Definition utf8BadWord c:=(U c<?U(W 128))||(U(W 192)<=?U c).
Definition utf8MaskWord c mask:=evalBin BAnd c(W mask).
Definition utf8ShiftWord c mask amount:=evalBin BShl(utf8MaskWord c mask)(W amount).
Definition utf8Char2Word a b:=evalBin BOr(utf8ShiftWord a 31 6)(utf8MaskWord b 63).
Definition utf8Char3Word a b c:=evalBin BOr(evalBin BOr(utf8ShiftWord a 15 12)(utf8ShiftWord b 63 6))(utf8MaskWord c 63).
Definition utf8Char4Word a b c d:=evalBin BOr(evalBin BOr(evalBin BOr(utf8ShiftWord a 7 18)(utf8ShiftWord b 63 12))(utf8ShiftWord c 63 6))(utf8MaskWord d 63).
Definition utf8CharModel m index ending:=
  let a:=utf8InputByte m index in
  if U a<?U(W 128)then(a,W 1)else
  if U a<?U(W 194)then(W 0,W 0)else
  if U a<?U(W 224)then
    if U ending<=?U(add index(W 1))then(W 0,W 0)else
    let b:=utf8InputByte m(add index(W 1))in
    if utf8BadWord b then(W 0,W 0)else(utf8Char2Word a b,W 2)
  else if U a<?U(W 240)then
    if U ending<=?U(add index(W 2))then(W 0,W 0)else
    let b:=utf8InputByte m(add index(W 1))in let c:=utf8InputByte m(add index(W 2))in
    if utf8BadWord b||utf8BadWord c then(W 0,W 0)else
    let v:=utf8Char3Word a b c in
    if (U v<?U(W 2048))||((U(W 55296)<=?U v)&&(U v<?U(W 57344)))then(W 0,W 0)else(v,W 3)
  else if U a<?U(W 245)then
    if U ending<=?U(add index(W 3))then(W 0,W 0)else
    let b:=utf8InputByte m(add index(W 1))in let c:=utf8InputByte m(add index(W 2))in let d:=utf8InputByte m(add index(W 3))in
    if utf8BadWord b||(utf8BadWord c||utf8BadWord d)then(W 0,W 0)else
    let v:=utf8Char4Word a b c d in
    if (U v<?U(W 65536))||(U(W 1114111)<?U v)then(W 0,W 0)else(v,W 4)
  else(W 0,W 0).
End AguaLFrontUtf8CharModel.
