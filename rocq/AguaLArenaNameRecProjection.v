(** Physical name records determine the runtime tag and the complete stored
    string component used by the recursor-name recognizer. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNamePhysicalView AguaLArenaNamePoolBytes
 AguaLArenaLevelColumnCode AguaLArenaHandleTagTable AguaLArenaHandleDecodedRead.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas
 AguaLArenaTable AguaLArenaNameGraph AguaLArenaNamePhysical AguaLArenaNamePhysicalView AguaLArenaNamePoolBytes
 AguaLArenaLevelColumnCode AguaLArenaHandleTagTable AguaLArenaHandleDecodedRead.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNameRecProjection.
Definition nameNodeTag node:=match node with NodeAnon=>0|NodeStr _ _=>1|NodeNum _ _=>2 end.
Definition NameRecRecordPayload m t i node:=match node with
 |NodeStr parent bytes=>field(constructorSchema CStr)m t i(W 0)=parent/\
 namePoolBytes m(field(constructorSchema CStr)m t i(W 1))(field(constructorSchema CStr)m t i(W 2))=bytes
 |_=>True end.
Definition NameRecPayload m h node:=match node with
 |NodeStr parent bytes=>readWord m(tierA 35(handleTierWord h))(mul(handleIndexWord h)(W 4))=parent/\
 namePoolBytes m(readWord m(tierA 35(handleTierWord h))(add(mul(handleIndexWord h)(W 4))(W 1)))
  (readWord m(tierA 35(handleTierWord h))(add(mul(handleIndexWord h)(W 4))(W 2)))=bytes
 |_=>True end.
Local Opaque U W mul add eqb count field decode isWide tier index.
Theorem name_record_projection m t g i node:physicalNameNode m t g i=Some node->
 g=nameNodeTag node/\NameRecRecordPayload m t i node.
Proof.
 intro View;unfold physicalNameNode in View.
 repeat match type of View with(if ?test then _ else _)=Some _=>
 let Test:=fresh "Test"in destruct test eqn:Test;try discriminate end.
 all:injection View as Node;subst node;split.
 all:try(match goal with H:(?g=? ?n)=true|-_=>apply Z.eqb_eq in H;exact H end).
 all:cbn[NameRecRecordPayload];auto.
Qed.
Local Transparent field.
Theorem name_rec_projection m h node:physicalNameView m h=Some node->
 handleTagWord arenaTagTable h=W(nameNodeTag node)/\NameRecPayload m h node.
Proof.
 intro View;unfold physicalNameView in View.
 destruct(U h<?hmodulus)eqn:Fit;[apply Z.ltb_lt in Fit|discriminate].
 destruct(isWide(@decode NameKind h))eqn:Shape;cbn[negb andb]in View;[discriminate|].
 destruct((tier(@decode NameKind h)=?0)||negb(eqb(readWord m(tier0 1)(W 1))(W 0)));[|discriminate].
 destruct(narrow_decoded_read NameKind h Fit Shape)as[Tag[Tier Index]].
 destruct(name_record_projection _ _ _ _ _ View)as[NodeTag Payload].
 split;[now rewrite Tag,NodeTag|].
 destruct node;cbn[NameRecPayload NameRecRecordPayload]in *;try exact I.
 rewrite Tier,Index;unfold field,address in Payload;cbn[constructorSchema recordArray recordWidth]in Payload.
 rewrite add_zero in Payload;exact Payload.
Qed.
End AguaLArenaNameRecProjection.
Print Assumptions AguaLArenaNameRecProjection.name_rec_projection.
