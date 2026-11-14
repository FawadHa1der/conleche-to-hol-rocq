(** Natural, value-erased observations of the direct source list loop.
    Its progress test is kept exactly, even though numEnd proves it redundant. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words ScanTypes Scan ScanCursor ScanCursorNumber ScanCursorResult
 AguaLFrontNatListCode.
Import ListNotations X64Words ScanTypes ScanCursorResult AguaLFrontNatListCode.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceNatListModel.
Definition wantWord(want:bool):=if want then W 1 else W 0.
Definition encodeListWords:=map(fun n=>W(Z.of_nat n)).
Definition sourceListWords(result:Result(list nat)):=match result with
 |Success values endpoint=>[endpoint;length values]|Failure _ _=>[0;0]end.
Inductive listSourceStep:=ListDone:list nat->listSourceStep |ListMore:nat->nat->bool->listSourceStep.
Definition listSourceNext b i count want:=
 if i<?length b then let c:=ScanCursor.byteAt b i in
 if Scan.isWs c then ListMore(Datatypes.S i)count want else
 if c=?93 then ListDone(if want&&negb(count=?0)then[0;0]else[Datatypes.S i;count])else
 if c=?44 then if want then ListDone[0;0]else ListMore(Datatypes.S i)count true else
 if Scan.isDigit c then if negb want then ListDone[0;0]else
 let ending:=ScanCursorNumber.numEnd b i in
 if ending=?i then ListDone[0;0]else
 if i<?ending then ListMore ending(Datatypes.S count)false else ListDone[0;0]
 else ListDone[0;0]else ListDone[0;0].
Definition encodeListStep next:=match next with
 |ListDone values=>NatListDone(encodeListWords values)
 |ListMore i count want=>NatListMore(W(Z.of_nat i))(W(Z.of_nat count))(wantWord want)end.
Fixpoint listSourceFuel fuel b i count want:=match fuel with
 |O=>None|Datatypes.S fuel=>match listSourceNext b i count want with
 |ListDone values=>Some values|ListMore i' count' want'=>listSourceFuel fuel b i' count' want' end end.
End AguaLFrontSourceNatListModel.
