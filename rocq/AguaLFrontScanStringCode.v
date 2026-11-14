(** Exact validating scan_string function from the pinned staged program. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLFrontUtf8CharModel
  AguaLFrontStrCloseCode AguaLFrontHasEscapeCode AguaLFrontUtf8ValidCode AguaLFrontUnescapeCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLFrontUtf8CharModel
  AguaLFrontStrCloseCode AguaLFrontHasEscapeCode AguaLFrontUtf8ValidCode AguaLFrontUnescapeCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontScanStringCode.
Definition scanStringStart:=Binary BAdd(Var 0)(Const(W 1)).
Definition scanStringQuote closeName hasName unescapeName validName:=
  Seq(Call[1%nat]closeName[scanStringStart])
  (Seq(Ite(Compare Eq(Var 1)(Const(W 0)))(Return[Const(W 0)])Skip)
  (Seq(Call[2%nat]hasName[scanStringStart;Var 1])
  (Seq(Ite(Compare Ne(Var 2)(Const(W 0)))
    (Call[3%nat]unescapeName[scanStringStart;Var 1])(Call[3%nat]validName[scanStringStart;Var 1]))
  (Seq(Ite(Compare Eq(Var 3)(Const(W 0)))(Return[Const(W 0)])Skip)
    (Return[Binary BAdd(Var 1)(Const(W 1))]))))).
Definition scanStringBody closeName hasName unescapeName validName:=
  Seq(Ite(CAnd(Compare Ult(Var 0)(Len8 243))(Compare Eq(Ld8 243(Var 0))(Const(W 34))))
    (scanStringQuote closeName hasName unescapeName validName)Skip)(Return[Const(W 0)]).
Definition exactScanString closeName hasName unescapeName validName:=
  FunDecl 1 4(scanStringBody closeName hasName unescapeName validName).
Definition scanStringQuoteModel fuel m closeClasses hasClasses validClasses index:=
    match strCloseModel fuel m closeClasses(add index(W 1))with
    |None=>None|Some ending=>if eqb ending(W 0)then Some(W 0)else
      let accepted:=if eqb(hasEscapeValue m hasClasses(add index(W 1))ending)(W 0)
        then utf8ValidModel fuel m validClasses(add index(W 1))ending
        else unescapeModel fuel m validClasses(add index(W 1))ending in
      match accepted with None=>None|Some value=>Some(if eqb value(W 0)then W 0 else add ending(W 1))end
    end.
Definition scanStringBodyModel fuel m closeClasses hasClasses validClasses index:=
  if(U index<?U(len8 m 243))&&eqb(utf8InputByte m index)(W 34)then
    scanStringQuoteModel fuel m closeClasses hasClasses validClasses index
  else Some(W 0).
Definition scanStringModel fuel m closeClasses hasClasses validClasses index:=match fuel with
  |O=>None|Datatypes.S fuel=>scanStringBodyModel fuel m closeClasses hasClasses validClasses index end.
End AguaLFrontScanStringCode.
