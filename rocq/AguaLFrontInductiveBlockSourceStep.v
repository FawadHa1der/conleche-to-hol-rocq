(** Strict parent block object control exposes all actual source readers, masks,
    updates, duplicate checks and the complete required-field close test. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From ConLeche Require Import ScanTypes ScanCursorResult ScanCursorObject ScanCursorIndDecl
 AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget AguaLFrontSourceObjectPrefix AguaLFrontSourceObjectMember
.
Import ListNotations ScanTypes ScanCursorResult ScanCursorObject AguaLFrontSourceMemberView AguaLFrontSourceMemberBudget
 AguaLFrontSourceObjectPrefix AguaLFrontSourceObjectMember.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveBlockSourceStep.
Definition blockLoop b cursor want seen record:=successOnly(scanLoop ScanCursorIndDecl.fields 26 b cursor want seen record).
Theorem block_loop_inside b cursor want seen record result ending:
 blockLoop b cursor want seen record=Some(result,ending)->cursor<length b.
Proof.
 unfold blockLoop,scanLoop;destruct(length b-cursor);[discriminate|].
 cbn[loopFuel];destruct(cursor<?length b)eqn:Inside;[intro Parsed;apply Nat.ltb_lt;exact Inside|discriminate].
Qed.
Theorem block_source_close b cursor want seen record position trailing result ending:
 memberView b cursor want=MemberClose position trailing->blockLoop b cursor want seen record=Some(result,ending)->
 Nat.land seen 26=26/\result=record/\ending=S position.
Proof.
 intros View Parsed;unfold blockLoop in Parsed;rewrite object_member,View in Parsed;cbn[finishComplete]in Parsed.
 destruct(trailing&&negb(seen=?0));[discriminate|].
 destruct(negb(Nat.land seen 26=?26))eqn:Complete;[discriminate|].
 apply Bool.negb_false_iff,Nat.eqb_eq in Complete;injection Parsed as <- <-;auto.
Qed.
Theorem block_source_field b cursor want seen record position key start result ending:
 memberView b cursor want=MemberField position key start->blockLoop b cursor want seen record=Some(result,ending)->
 exists slot next endpoint,ScanCursorIndDecl.fields key=Some slot/\Nat.land seen(mask slot)=0/\
 read slot b start record=Success next endpoint/\position<endpoint/\
 blockLoop b endpoint false(Nat.lor seen(mask slot))next=Some(result,ending).
Proof.
 intros View Parsed;unfold blockLoop in Parsed;rewrite object_member,View in Parsed;cbn[finishComplete]in Parsed.
 destruct(ScanCursorIndDecl.fields key)as[slot|]eqn:Field;[|discriminate].
 destruct(negb(Nat.land seen(mask slot)=?0))eqn:Fresh;[discriminate|].
 destruct(read slot b start record)as[next endpoint|tag errorPosition]eqn:Read;[|discriminate].
 destruct(position<?endpoint)eqn:Progress;[|discriminate].
 apply Bool.negb_false_iff,Nat.eqb_eq in Fresh;apply Nat.ltb_lt in Progress.
 exists slot,next,endpoint;repeat split;assumption.
Qed.
Theorem block_source_key_cases key slot:ScanCursorIndDecl.fields key=Some slot->
 key=kAll\/key=kCtors\/key=kIsUnsafe\/key=kRecs\/key=kTypes.
Proof. destruct key;cbn[ScanCursorIndDecl.fields];intro Field;try discriminate;tauto. Qed.
End AguaLFrontInductiveBlockSourceStep.
Print Assumptions AguaLFrontInductiveBlockSourceStep.block_source_field.
