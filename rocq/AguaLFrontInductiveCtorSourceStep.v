(** Strict constructor object control exposes all actual source readers, masks,
    updates, duplicate checks and the complete required-field close test. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import ScanTypes ScanCursorResult ScanCursorObject ScanCursorIndCtor
 AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceObjectPrefix AguaLFrontSourceObjectMember
 AguaLFrontInductiveCtorSourceSlots.
Import ListNotations ScanTypes ScanCursorResult ScanCursorObject AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget
 AguaLFrontSourceObjectPrefix AguaLFrontSourceObjectMember AguaLFrontInductiveCtorSourceSlots.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCtorSourceStep.
Definition ctorLoop b cursor want seen record:=successOnly(scanLoop ScanCursorIndCtor.fields 252 b cursor want seen record).
Theorem ctor_loop_inside b cursor want seen record result ending:
 ctorLoop b cursor want seen record=Some(result,ending)->cursor<length b.
Proof.
 unfold ctorLoop,scanLoop;destruct(length b-cursor);[discriminate|].
 cbn[loopFuel];destruct(cursor<?length b)eqn:Inside;[intro Parsed;apply Nat.ltb_lt;exact Inside|discriminate].
Qed.
Theorem ctor_source_close b cursor want seen record position trailing result ending:
 memberView b cursor want=MemberClose position trailing->ctorLoop b cursor want seen record=Some(result,ending)->
 Nat.land seen 252=252/\result=record/\ending=S position.
Proof.
 intros View Parsed;unfold ctorLoop in Parsed;rewrite object_member,View in Parsed;cbn[finishComplete]in Parsed.
 destruct(trailing&&negb(seen=?0));[discriminate|].
 destruct(negb(Nat.land seen 252=?252))eqn:Complete;[discriminate|].
 apply Bool.negb_false_iff,Nat.eqb_eq in Complete;injection Parsed as <- <-;auto.
Qed.
Theorem ctor_source_field b cursor want seen record position key start result ending:
 memberView b cursor want=MemberField position key start->ctorLoop b cursor want seen record=Some(result,ending)->
 exists slot next endpoint,ScanCursorIndCtor.fields key=Some slot/\Nat.land seen(mask slot)=0/\
 read slot b start record=Success next endpoint/\position<endpoint/\
 ctorLoop b endpoint false(Nat.lor seen(mask slot))next=Some(result,ending).
Proof.
 intros View Parsed;unfold ctorLoop in Parsed;rewrite object_member,View in Parsed;cbn[finishComplete]in Parsed.
 destruct(ScanCursorIndCtor.fields key)as[slot|]eqn:Field;[|discriminate].
 destruct(negb(Nat.land seen(mask slot)=?0))eqn:Fresh;[discriminate|].
 destruct(read slot b start record)as[next endpoint|tag errorPosition]eqn:Read;[|discriminate].
 destruct(position<?endpoint)eqn:Progress;[|discriminate].
 apply Bool.negb_false_iff,Nat.eqb_eq in Fresh;apply Nat.ltb_lt in Progress.
 exists slot,next,endpoint;repeat split;assumption.
Qed.
Theorem ctor_source_key_cases key slot:ScanCursorIndCtor.fields key=Some slot->
 (exists index,ctorNaturalIndex key=Some index)\/(exists index,ctorOptionalIndex key=Some index)\/
 key=kIsUnsafe\/key=kLevelParams.
Proof.
 destruct key;cbn[ScanCursorIndCtor.fields];intro Field;try discriminate;
 try(solve[left;eexists;reflexivity]);try(solve[right;left;eexists;reflexivity]);tauto.
Qed.
End AguaLFrontInductiveCtorSourceStep.
Print Assumptions AguaLFrontInductiveCtorSourceStep.ctor_source_field.
