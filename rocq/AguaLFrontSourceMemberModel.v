(** Natural source observations of the shared object-loop prefix: whitespace,
    comma alternation, closing brace, keyEnd/valueAt and the direct keyAt switch.
    Record field-set, duplicate-key and required-field checks follow afterward. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words ScanTypes Scan ScanCursor ScanCursorKey ScanCursorValue ScanFastKey
 AguaLFrontKeyOracle AguaLFrontMemberCode.
Import ListNotations X64Words ScanTypes AguaLFrontKeyOracle AguaLFrontMemberCode.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontSourceMemberModel.
Definition encodeMember := map(fun n=>W(Z.of_nat n)).
Definition sourceMemberError := [0;0;0;0;0].
Definition sourceMemberQuote b i want :=
 if want=?0 then sourceMemberError else
 let ending:=ScanCursorKey.keyEnd b(i+1)in
 if ending=?0 then sourceMemberError else
 let value:=ScanCursorValue.valueAt b i ending in
 if value=?i then sourceMemberError else
 [2;i;want;keyCode(ScanFastKey.keyAt b i(ending-(i+1)));value].
Inductive sourceMemberStep := SourceDone:list nat->sourceMemberStep | SourceMore:nat->nat->sourceMemberStep.
Definition sourceMemberNext b i want :=
 if i<?length b then let c:=ScanCursor.byteAt b i in
 if Scan.isWs c then SourceMore(Datatypes.S i)want else
 if c=?125 then SourceDone[1;i;want;0;0]else
 if c=?44 then if negb(want=?0)then SourceDone sourceMemberError else SourceMore(Datatypes.S i)1 else
 if c=?34 then SourceDone(sourceMemberQuote b i want)else SourceDone sourceMemberError
 else SourceDone sourceMemberError.
Definition encodeMemberStep step := match step with
 | SourceDone values=>MemberDone(encodeMember values)
 | SourceMore index want=>MemberMore(W(Z.of_nat index))(W(Z.of_nat want))end.
Fixpoint sourceMemberFuel fuel b i want := match fuel with
 | O=>None
 | Datatypes.S fuel=>match sourceMemberNext b i want with
   | SourceDone values=>Some values
   | SourceMore next want'=>sourceMemberFuel fuel b next want' end end.
End AguaLFrontSourceMemberModel.
