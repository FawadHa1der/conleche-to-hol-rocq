(** Strict type-object object control exposes all actual source readers, masks,
    updates, duplicate checks and the complete required-field close test. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import ScanTypes ScanCursorResult ScanCursorObject ScanCursorIndType
 AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceObjectPrefix AguaLFrontSourceObjectMember
 AguaLFrontInductiveTypeSourceSlots.
Import ListNotations ScanTypes ScanCursorResult ScanCursorObject AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget
 AguaLFrontSourceObjectPrefix AguaLFrontSourceObjectMember AguaLFrontInductiveTypeSourceSlots.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveTypeSourceStep.
Definition typeLoop b cursor want seen record:=successOnly(scanLoop ScanCursorIndType.fields 2046 b cursor want seen record).
Theorem type_loop_inside b cursor want seen record result ending:
 typeLoop b cursor want seen record=Some(result,ending)->cursor<length b.
Proof.
 unfold typeLoop,scanLoop;destruct(length b-cursor);[discriminate|].
 cbn[loopFuel];destruct(cursor<?length b)eqn:Inside;[intro Parsed;apply Nat.ltb_lt;exact Inside|discriminate].
Qed.
Theorem type_source_close b cursor want seen record position trailing result ending:
 memberView b cursor want=MemberClose position trailing->typeLoop b cursor want seen record=Some(result,ending)->
 Nat.land seen 2046=2046/\result=record/\ending=S position.
Proof.
 intros View Parsed;unfold typeLoop in Parsed;rewrite object_member,View in Parsed;cbn[finishComplete]in Parsed.
 destruct(trailing&&negb(seen=?0));[discriminate|].
 destruct(negb(Nat.land seen 2046=?2046))eqn:Complete;[discriminate|].
 apply Bool.negb_false_iff,Nat.eqb_eq in Complete;injection Parsed as <- <-;auto.
Qed.
Theorem type_source_field b cursor want seen record position key start result ending:
 memberView b cursor want=MemberField position key start->typeLoop b cursor want seen record=Some(result,ending)->
 exists slot next endpoint,ScanCursorIndType.fields key=Some slot/\Nat.land seen(mask slot)=0/\
 read slot b start record=Success next endpoint/\position<endpoint/\
 typeLoop b endpoint false(Nat.lor seen(mask slot))next=Some(result,ending).
Proof.
 intros View Parsed;unfold typeLoop in Parsed;rewrite object_member,View in Parsed;cbn[finishComplete]in Parsed.
 destruct(ScanCursorIndType.fields key)as[slot|]eqn:Field;[|discriminate].
 destruct(negb(Nat.land seen(mask slot)=?0))eqn:Fresh;[discriminate|].
 destruct(read slot b start record)as[next endpoint|tag errorPosition]eqn:Read;[|discriminate].
 destruct(position<?endpoint)eqn:Progress;[|discriminate].
 apply Bool.negb_false_iff,Nat.eqb_eq in Fresh;apply Nat.ltb_lt in Progress.
 exists slot,next,endpoint;repeat split;assumption.
Qed.
Theorem type_source_key_cases key slot:ScanCursorIndType.fields key=Some slot->
 (exists index,typeNaturalIndex key=Some index)\/(exists index,typeBooleanIndex key=Some index)\/
 key=kLevelParams\/key=kAll\/key=kCtors.
Proof.
 destruct key;cbn[ScanCursorIndType.fields];intro Field;try discriminate;
 try(solve[left;eexists;reflexivity]);try(solve[right;left;eexists;reflexivity]);tauto.
Qed.
End AguaLFrontInductiveTypeSourceStep.
Print Assumptions AguaLFrontInductiveTypeSourceStep.type_source_field.
