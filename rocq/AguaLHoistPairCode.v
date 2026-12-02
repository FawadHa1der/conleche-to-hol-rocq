(** The original application, lambda and forall arms traverse the two
    concrete packed fields, with application using its wide-handle index. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaPackKey AguaLArenaPairFields AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprViewProjection
 AguaLArenaLevelColumnCode AguaLHoistWideHandle AguaLHoistExprPayload.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaPackKey AguaLArenaPairFields AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprViewProjection
 AguaLArenaLevelColumnCode AguaLHoistWideHandle AguaLHoistExprPayload.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistPairCode.
Definition pairIndexExpr (wide:bool) value:=if wide then Binary BAnd(Binary BAdd(Const(W 1073741824))value)(Const(W 2147483647))else handleIndexExpr value.
Definition pairIndexWord (wide:bool) value:=if wide then wideIndexWord value else handleIndexWord value.
Definition pairState wide s:=setLoc(setLoc s 7(handleTierWord(locals s 0)))8(pairIndexWord wide(locals s 0)).
Definition pairTail array walkName:=
 Seq(Call[5%nat]walkName[Ld32H array(Var 7)(Var 8)false;Var 1;Var 2;Var 3;Var 4;Var 5;Var 6])
 (Seq(Call[5%nat]walkName[Ld32H array(Var 7)(Var 8)true;Var 1;Var 2;Var 3;Var 4;Var 5;Var 6])(Return[Var 5])).
Definition pairBody wide array walkName:=Seq(Assign 7(handleTierExpr(Var 0)))
 (Seq(Assign 8(pairIndexExpr wide(Var 0)))(pairTail array walkName)).
Definition exactHoistPair wide array walkName:=FunDecl 7 9(pairBody wide array walkName).
Definition pairWord m wide array key:=readWord m(tierA array(handleTierWord key))(pairIndexWord wide key).
Definition pairLow m wide array key:=keyLow(pairWord m wide array key).
Definition pairHigh m wide array key:=keyHigh(pairWord m wide array key).
Theorem head p k wide array walkName s signal final:
 step p k(pairBody wide array walkName)s=Ok(signal,final)->
 step p k(pairTail array walkName)(pairState wide s)=Ok(signal,final).
Proof. destruct wide;exact(fun Run=>Run). Qed.
Local Opaque U W evalBin add handleTierWord handleIndexWord wideIndexWord.
Theorem application m h funn arg:
 physicalExprView m h=Some(NodeApp funn arg)->pairLow m true 4 h=funn/\pairHigh m true 4 h=arg.
Proof.
 intro View;pose proof(physical_payload m h(NodeApp funn arg)View)as[Tag Payload].
 cbn[recordPayload runtimeIndex]in Payload;unfold packedFieldLow,packedFieldHigh,field,address in Payload;
 cbn[constructorSchema recordArray recordWidth]in Payload;rewrite unit_field_index in Payload;exact Payload.
Qed.
Theorem lambda m h ty body:
 physicalExprView m h=Some(NodeLam ty body)->pairLow m false 27 h=ty/\pairHigh m false 27 h=body.
Proof.
 intro View;pose proof(physical_payload m h(NodeLam ty body)View)as[Tag Payload].
 cbn[recordPayload runtimeIndex]in Payload;unfold packedFieldLow,packedFieldHigh,field,address in Payload;
 cbn[constructorSchema recordArray recordWidth]in Payload;rewrite unit_field_index in Payload;exact Payload.
Qed.
Theorem forall_ m h ty body:
 physicalExprView m h=Some(NodeForall ty body)->pairLow m false 29 h=ty/\pairHigh m false 29 h=body.
Proof.
 intro View;pose proof(physical_payload m h(NodeForall ty body)View)as[Tag Payload].
 cbn[recordPayload runtimeIndex]in Payload;unfold packedFieldLow,packedFieldHigh,field,address in Payload;
 cbn[constructorSchema recordArray recordWidth]in Payload;rewrite unit_field_index in Payload;exact Payload.
Qed.
End AguaLHoistPairCode.
Print Assumptions AguaLHoistPairCode.head.
Print Assumptions AguaLHoistPairCode.application.
