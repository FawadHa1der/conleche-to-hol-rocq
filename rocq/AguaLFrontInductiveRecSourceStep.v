(** Strict recursor object control exposes all actual source readers, masks,
    updates, duplicate checks and the complete required-field close test. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import ScanTypes ScanCursorResult ScanCursorObject ScanCursorIndRec
 AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceObjectPrefix AguaLFrontSourceObjectMember
 AguaLFrontInductiveRecSourceSlots.
Import ListNotations ScanTypes ScanCursorResult ScanCursorObject AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget
 AguaLFrontSourceObjectPrefix AguaLFrontSourceObjectMember AguaLFrontInductiveRecSourceSlots.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecSourceStep.
Definition recLoop b cursor want seen record:=successOnly(scanLoop ScanCursorIndRec.fields 2046 b cursor want seen record).
Theorem rec_loop_inside b cursor want seen record result ending:
 recLoop b cursor want seen record=Some(result,ending)->cursor<length b.
Proof.
 unfold recLoop,scanLoop;destruct(length b-cursor);[discriminate|].
 cbn[loopFuel];destruct(cursor<?length b)eqn:Inside;[intro Parsed;apply Nat.ltb_lt;exact Inside|discriminate].
Qed.
Theorem rec_source_close b cursor want seen record position trailing result ending:
 memberView b cursor want=MemberClose position trailing->recLoop b cursor want seen record=Some(result,ending)->
 Nat.land seen 2046=2046/\result=record/\ending=S position.
Proof.
 intros View Parsed;unfold recLoop in Parsed;rewrite object_member,View in Parsed;cbn[finishComplete]in Parsed.
 destruct(trailing&&negb(seen=?0));[discriminate|].
 destruct(negb(Nat.land seen 2046=?2046))eqn:Complete;[discriminate|].
 apply Bool.negb_false_iff,Nat.eqb_eq in Complete;injection Parsed as <- <-;auto.
Qed.
Theorem rec_source_field b cursor want seen record position key start result ending:
 memberView b cursor want=MemberField position key start->recLoop b cursor want seen record=Some(result,ending)->
 exists slot next endpoint,ScanCursorIndRec.fields key=Some slot/\Nat.land seen(mask slot)=0/\
 read slot b start record=Success next endpoint/\position<endpoint/\
 recLoop b endpoint false(Nat.lor seen(mask slot))next=Some(result,ending).
Proof.
 intros View Parsed;unfold recLoop in Parsed;rewrite object_member,View in Parsed;cbn[finishComplete]in Parsed.
 destruct(ScanCursorIndRec.fields key)as[slot|]eqn:Field;[|discriminate].
 destruct(negb(Nat.land seen(mask slot)=?0))eqn:Fresh;[discriminate|].
 destruct(read slot b start record)as[next endpoint|tag errorPosition]eqn:Read;[|discriminate].
 destruct(position<?endpoint)eqn:Progress;[|discriminate].
 apply Bool.negb_false_iff,Nat.eqb_eq in Fresh;apply Nat.ltb_lt in Progress.
 exists slot,next,endpoint;repeat split;assumption.
Qed.
Theorem rec_source_key_cases key slot:ScanCursorIndRec.fields key=Some slot->
 (exists index,recNaturalIndex key=Some index)\/(exists index,recBooleanIndex key=Some index)\/
 key=kLevelParams\/key=kAll\/key=kRules.
Proof.
 destruct key;cbn[ScanCursorIndRec.fields];intro Field;try discriminate;
 try(solve[left;eexists;reflexivity]);try(solve[right;left;eexists;reflexivity]);tauto.
Qed.
End AguaLFrontInductiveRecSourceStep.
Print Assumptions AguaLFrontInductiveRecSourceStep.rec_source_field.
