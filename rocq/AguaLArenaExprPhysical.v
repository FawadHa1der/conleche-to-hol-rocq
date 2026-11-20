(** Concrete expression record readers for all ten constructors. Packed
    fields, literal discriminator, pool limbs and string bytes are read from
    the actual memory. No expression interpretation function is supplied. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaPool AguaLArenaNamePoolBytes AguaLArenaPairFields AguaLArenaExprGraph.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaPool AguaLArenaNamePoolBytes AguaLArenaPairFields AguaLArenaExprGraph.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaExprPhysical.
Definition exprPoolWords m offset length:=
 List.map(fun i=>poolRead m(add offset(W(Z.of_nat i))))(seq 0(Z.to_nat(U length))).
Fixpoint exprLimbValue(limbs:list word):nat:=match limbs with
 |[]=>0%nat|limb::rest=>(Z.to_nat(U limb)+Z.to_nat wordModulus*exprLimbValue rest)%nat end.
Definition physicalExprLiteral m t i:=
 let schema:=constructorSchema CLit in
 let kind:=field schema m t i(W 0)in
 let offset:=field schema m t i(W 1)in
 let length:=field schema m t i(W 2)in
 if eqb kind(W 0)then Some(ExprNat(exprLimbValue(exprPoolWords m offset length)))else
 if eqb kind(W 1)then Some(ExprString(namePoolBytes m offset length))else None.
Definition exprRecordFields c m t i:option exprNode:=
 let schema:=constructorSchema c in match c with
 |CBVar=>Some(NodeBvar(field schema m t i(W 0)))
 |CFVar=>Some(NodeFvar(field schema m t i(W 0))(field schema m t i(W 1)))
 |CSort=>Some(NodeSort(field schema m t i(W 0)))
 |CConst=>Some(NodeConst(packedFieldLow schema m t i)(packedFieldHigh schema m t i))
 |CApp=>Some(NodeApp(packedFieldLow schema m t i)(packedFieldHigh schema m t i))
 |CLam=>Some(NodeLam(packedFieldLow schema m t i)(packedFieldHigh schema m t i))
 |CForall=>Some(NodeForall(packedFieldLow schema m t i)(packedFieldHigh schema m t i))
 |CLet=>Some(NodeLet(packedFieldLow schema m t i)(packedFieldHigh schema m t i)(field schema m t i(W 1)))
 |CLit=>option_map NodeLit(physicalExprLiteral m t i)
 |CProj=>Some(NodeProj(packedFieldLow schema m t i)(field schema m t i(W 1))(packedFieldHigh schema m t i))
 |_=>None end.
Definition physicalExprRecord c m t i:=
 if U i<?U(count(constructorSchema c)m t)then exprRecordFields c m t i else None.
Definition physicalExprNarrow m t g i:=
 if g=?0 then physicalExprRecord CBVar m t i else
 if g=?1 then physicalExprRecord CFVar m t i else
 if g=?2 then physicalExprRecord CSort m t i else
 if g=?3 then physicalExprRecord CConst m t i else
 if g=?5 then physicalExprRecord CLam m t i else
 if g=?6 then physicalExprRecord CForall m t i else
 if g=?7 then physicalExprRecord CLet m t i else
 if g=?8 then physicalExprRecord CLit m t i else
 if g=?9 then physicalExprRecord CProj m t i else None.
Definition physicalExprView m h:=
 if U h<?hmodulus then let d:=@decode ExprKind h in
 if(tier d=?0)||negb(eqb(readWord m(tier0 1)(W 1))(W 0))then
 if isWide d then physicalExprRecord CApp m(W(tier d))(W(index d))
 else physicalExprNarrow m(W(tier d))(tag d)(W(index d))else None else None.
End AguaLArenaExprPhysical.
