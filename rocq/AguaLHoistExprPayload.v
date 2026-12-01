(** Every expression node exposes the exact concrete fields traversed by
    hoisting, including the separate wide application index encoding. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaPairFields AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprViewProjection AguaLArenaLevelColumnCode
 AguaLArenaHandleTagTable AguaLArenaHandleDecodedRead AguaLHoistWideHandle.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaPairFields AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprViewProjection AguaLArenaLevelColumnCode
 AguaLArenaHandleTagTable AguaLArenaHandleDecodedRead AguaLHoistWideHandle.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLHoistExprPayload.
Definition recordPayload m t i node:=match node with
 |NodeBvar value=>field(constructorSchema CBVar)m t i(W 0)=value
 |NodeFvar name ty=>field(constructorSchema CFVar)m t i(W 0)=name/\field(constructorSchema CFVar)m t i(W 1)=ty
 |NodeSort level=>field(constructorSchema CSort)m t i(W 0)=level
 |NodeConst name levels=>packedFieldLow(constructorSchema CConst)m t i=name/\packedFieldHigh(constructorSchema CConst)m t i=levels
 |NodeApp funn arg=>packedFieldLow(constructorSchema CApp)m t i=funn/\packedFieldHigh(constructorSchema CApp)m t i=arg
 |NodeLam ty body=>packedFieldLow(constructorSchema CLam)m t i=ty/\packedFieldHigh(constructorSchema CLam)m t i=body
 |NodeForall ty body=>packedFieldLow(constructorSchema CForall)m t i=ty/\packedFieldHigh(constructorSchema CForall)m t i=body
 |NodeLet ty value body=>packedFieldLow(constructorSchema CLet)m t i=ty/\packedFieldHigh(constructorSchema CLet)m t i=value/\field(constructorSchema CLet)m t i(W 1)=body
 |NodeLit value=>physicalExprLiteral m t i=Some value
 |NodeProj name index value=>packedFieldLow(constructorSchema CProj)m t i=name/\field(constructorSchema CProj)m t i(W 1)=index/\packedFieldHigh(constructorSchema CProj)m t i=value
 end.
Definition runtimeIndex h node:=match node with NodeApp _ _=>wideIndexWord h|_=>handleIndexWord h end.
Local Opaque U W mul add eqb count field physicalExprLiteral decode isWide tier index.
Theorem narrow_payload m t tag position node:
 physicalExprNarrow m t tag position=Some node->tag=nodeTag node/\recordPayload m t position node.
Proof.
 intro View;unfold physicalExprNarrow,physicalExprRecord,exprRecordFields in View.
 remember(physicalExprLiteral m t position)as literal eqn:Literal in View.
 destruct literal;cbn[option_map]in View.
 all:repeat match type of View with
 |(if ?test then _ else _)=Some _=>let Test:=fresh "Test" in destruct test eqn:Test;try discriminate
 end.
 all:injection View as Node;subst node;split.
 all:try(match goal with H:(?g=? ?n)=true|-_=>apply Z.eqb_eq in H;exact H end).
 all:cbn[recordPayload];repeat split;try reflexivity;exact(eq_sym Literal).
Qed.
Theorem physical_payload m h node:physicalExprView m h=Some node->
 handleTagWord arenaTagTable h=W(nodeTag node)/\recordPayload m(handleTierWord h)(runtimeIndex h node)node.
Proof.
 intro View;pose proof(physical_expr_projection m h node View)as[Tag SmallPayload];split;[exact Tag|].
 unfold physicalExprView in View;destruct(U h<?hmodulus)eqn:Fit;[apply Z.ltb_lt in Fit|discriminate].
 destruct((tier(@decode ExprKind h)=?0)||negb(eqb(readWord m(tier0 1)(W 1))(W 0)));[|discriminate].
 destruct(isWide(@decode ExprKind h))eqn:Shape.
 - unfold physicalExprRecord,exprRecordFields in View.
   match type of View with context[if ?test then _ else _]=>destruct test end;[|discriminate].
   injection View as Node;subst node;cbn[runtimeIndex recordPayload].
   destruct(AguaLHoistWideHandle.decoded ExprKind h Fit Shape)as[Tier Index];rewrite Tier,Index;split;reflexivity.
 - destruct(narrow_decoded_read ExprKind h Fit Shape)as[TagRead[Tier Index]].
   destruct(narrow_payload _ _ _ _ _ View)as[NodeTag Payload].
   destruct node;cbn[runtimeIndex]in *;try(rewrite Tier,Index;exact Payload).
   change(tag(@decode ExprKind h)=4)in NodeTag;rewrite NodeTag in View.
   cbn[physicalExprNarrow]in View;discriminate.
Qed.
End AguaLHoistExprPayload.
Print Assumptions AguaLHoistExprPayload.physical_payload.
