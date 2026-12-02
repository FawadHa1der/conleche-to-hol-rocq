(** Exact remaining recursive expression arms and their physical fields. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaPackKey AguaLArenaPairFields AguaLArenaExprGraph AguaLArenaExprPhysical
 AguaLArenaLevelColumnCode AguaLHoistExprPayload AguaLHoistPairCode.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaPackKey AguaLArenaPairFields AguaLArenaExprGraph AguaLArenaExprPhysical
 AguaLArenaLevelColumnCode AguaLHoistExprPayload AguaLHoistPairCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistOtherCode.
Definition doubleIndex:=Binary BMul(Var 8)(Const(W 2)).
Definition nextIndex:=Binary BAdd doubleIndex(Const(W 1)).
Definition walkCall name value:=Call[5%nat]name[value;Var 1;Var 2;Var 3;Var 4;Var 5;Var 6].
Definition noteCall name value:=Call[5%nat]name[value;Var 1;Var 2;Var 3;Var 4;Var 5].
Definition fvarTail walkName:=Seq(walkCall walkName(Ld64T 25(Var 7)nextIndex))(Return[Var 5]).
Definition letTail walkName:=Seq(walkCall walkName(Ld32H 20(Var 7)doubleIndex false))
 (Seq(walkCall walkName(Ld32H 20(Var 7)doubleIndex true))
 (Seq(walkCall walkName(Ld64T 20(Var 7)nextIndex))(Return[Var 5]))).
Definition projTail noteName walkName:=Seq(noteCall noteName(Ld32H 31(Var 7)doubleIndex false))
 (Seq(walkCall walkName(Ld32H 31(Var 7)doubleIndex true))(Return[Var 5])).
Definition narrowHead tail:=Seq(Assign 7(handleTierExpr(Var 0)))(Seq(Assign 8(handleIndexExpr(Var 0)))tail).
Definition exactHoistOther tail:=FunDecl 7 9(narrowHead tail).
Definition doubleWord m array t i:=readWord m(tierA array t)(mul i(W 2)).
Definition nextWord m array t i:=readWord m(tierA array t)(add(mul i(W 2))(W 1)).
Theorem head p k tail s signal final:
 step p k(narrowHead tail)s=Ok(signal,final)->step p k tail(pairState false s)=Ok(signal,final).
Proof. exact(fun Run=>Run). Qed.
Local Opaque U W evalBin mul add handleTierWord handleIndexWord.
Theorem fvar m h name ty:physicalExprView m h=Some(NodeFvar name ty)->
 nextWord m 25(handleTierWord h)(handleIndexWord h)=ty.
Proof.
 intro View;pose proof(physical_payload m h(NodeFvar name ty)View)as[Tag[Name FieldTy]].
 exact FieldTy.
Qed.
Theorem let_ m h ty value body:physicalExprView m h=Some(NodeLet ty value body)->
 keyLow(doubleWord m 20(handleTierWord h)(handleIndexWord h))=ty/\
 keyHigh(doubleWord m 20(handleTierWord h)(handleIndexWord h))=value/\
 nextWord m 20(handleTierWord h)(handleIndexWord h)=body.
Proof.
 intro View;pose proof(physical_payload m h(NodeLet ty value body)View)as[Tag Payload].
 cbn[recordPayload runtimeIndex]in Payload;unfold packedFieldLow,packedFieldHigh,field,address in Payload;
 cbn[constructorSchema recordArray recordWidth]in Payload;rewrite add_zero in Payload;exact Payload.
Qed.
Theorem proj m h name index value:physicalExprView m h=Some(NodeProj name index value)->
 keyLow(doubleWord m 31(handleTierWord h)(handleIndexWord h))=name/\
 keyHigh(doubleWord m 31(handleTierWord h)(handleIndexWord h))=value.
Proof.
 intro View;pose proof(physical_payload m h(NodeProj name index value)View)as[Tag[Name[Index Value]]].
 unfold packedFieldLow,packedFieldHigh,field,address in Name,Value;
 cbn[constructorSchema recordArray recordWidth]in Name,Value;rewrite add_zero in Name,Value;exact(conj Name Value).
Qed.
End AguaLHoistOtherCode.
Print Assumptions AguaLHoistOtherCode.let_.
