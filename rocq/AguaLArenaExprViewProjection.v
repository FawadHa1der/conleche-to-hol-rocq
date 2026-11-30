(** Physical expression records determine the exact runtime tag and the
    forall/sort payload needed by the validator's telescope routines. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaPackKey AguaLArenaPairFields
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaLevelColumnCode AguaLArenaHandleTagTable
 AguaLArenaHandleDecodedRead.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle
 AguaLArenaSchema AguaLArenaSchemas AguaLArenaPackKey AguaLArenaPairFields
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaLevelColumnCode AguaLArenaHandleTagTable
 AguaLArenaHandleDecodedRead.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaExprViewProjection.
Definition nodeTag node:=match node with
 |NodeBvar _=>0|NodeFvar _ _=>1|NodeSort _=>2|NodeConst _ _=>3|NodeApp _ _=>4
 |NodeLam _ _=>5|NodeForall _ _=>6|NodeLet _ _ _=>7|NodeLit _=>8|NodeProj _ _ _=>9 end.
Definition NodePayload m h node:=match node with
 |NodeForall ty body=>
 keyLow(readWord m(tierA 29(handleTierWord h))(handleIndexWord h))=ty/\
 keyHigh(readWord m(tierA 29(handleTierWord h))(handleIndexWord h))=body
 |NodeSort level=>readWord m(tierA 16(handleTierWord h))(handleIndexWord h)=level
 |_=>True end.
Local Opaque U W mul add eqb count field physicalExprLiteral decode isWide tier index.
Lemma unit_field_index i:add(mul i(W 1))(W 0)=i.
Proof. rewrite add_zero;apply U_injective;rewrite mul_unsigned;change((U i*1)mod wordModulus=U i);rewrite Z.mul_1_r;apply Z.mod_small,U_range. Qed.
Definition RecordPayload m t i node:=match node with
 |NodeForall ty body=>packedFieldLow(constructorSchema CForall)m t i=ty/\packedFieldHigh(constructorSchema CForall)m t i=body
 |NodeSort level=>field(constructorSchema CSort)m t i(W 0)=level
 |_=>True end.
Theorem narrow_projection m t g i node:physicalExprNarrow m t g i=Some node->
 g=nodeTag node/\RecordPayload m t i node.
Proof.
 intro View;unfold physicalExprNarrow,physicalExprRecord,exprRecordFields in View.
 remember(physicalExprLiteral m t i)as literal eqn:Literal in View.
 destruct literal;cbn[option_map]in View.
 all:repeat match type of View with
 |(if ?test then _ else _)=Some _=>let Test:=fresh "Test" in destruct test eqn:Test;try discriminate
 end.
 all:injection View as Node;subst node;split.
 all:try(match goal with H:(?g=? ?n)=true|-_=>apply Z.eqb_eq in H;exact H end).
 all:cbn[RecordPayload];auto.
Qed.
Local Transparent field.
Theorem physical_expr_projection m h node:physicalExprView m h=Some node->
 handleTagWord arenaTagTable h=W(nodeTag node)/\NodePayload m h node.
Proof.
 intro View;unfold physicalExprView in View.
 destruct(U h<?hmodulus)eqn:Fit;[apply Z.ltb_lt in Fit|discriminate].
 rewrite(decoded_tag_read ExprKind h Fit).
 destruct((tier(@decode ExprKind h)=?0)||negb(eqb(readWord m(tier0 1)(W 1))(W 0)));[|discriminate].
 destruct(isWide(@decode ExprKind h))eqn:Shape.
 - unfold physicalExprRecord,exprRecordFields in View.
   match type of View with context[if ?test then _ else _]=>destruct test end;[|discriminate].
   injection View as Node;subst node;split;[unfold tag;rewrite Shape;reflexivity|exact I].
 - destruct(narrow_decoded_read ExprKind h Fit Shape)as[Tag[Tier Index]].
   destruct(narrow_projection _ _ _ _ _ View)as[NodeTag Payload].
   split;[now rewrite NodeTag|].
   destruct node;cbn[NodePayload RecordPayload]in *;try exact I;
    rewrite Tier,Index;unfold packedFieldLow,packedFieldHigh,field,address in Payload;
    cbn[constructorSchema recordArray recordWidth]in Payload;rewrite unit_field_index in Payload;exact Payload.
Qed.
End AguaLArenaExprViewProjection.
Print Assumptions AguaLArenaExprViewProjection.physical_expr_projection.
