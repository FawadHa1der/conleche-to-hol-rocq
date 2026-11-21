(** Successful strict object loops return an in-input closing endpoint,
    independent of source field order or intermediate numeric values. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import ScanTypes Scan ScanCursor ScanCursorResult ScanCursorObject ScanCursorRule ScanFastKey ScanCursorKey ScanCursorValue.
Import ListNotations ScanTypes ScanCursorResult ScanCursorObject.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRuleSourceBounds.
Theorem object_loop_endpoint_bound State fields required fuel b cursor want seen(state:State)result ending:
 loopFuel fields required fuel b cursor want seen state=Success result ending->ending<=length b.
Proof.
 revert cursor want seen state;induction fuel as[|fuel IH];intros cursor want seen state Parsed;[discriminate|].
 cbn[loopFuel]in Parsed;destruct(cursor<?length b)eqn:Inside;[apply Nat.ltb_lt in Inside|discriminate].
 destruct(Scan.isWs(ScanCursor.byteAt b cursor));[eapply IH;exact Parsed|].
 destruct(ScanCursor.byteAt b cursor=?125).
 - destruct(want&&negb(seen=?0));[discriminate|].
   destruct(negb(Nat.land seen required=?required));[discriminate|injection Parsed as <- <-;lia].
 - destruct(ScanCursor.byteAt b cursor=?44);[destruct want;[discriminate|eapply IH;exact Parsed]|].
   destruct(ScanCursor.byteAt b cursor=?34);[|discriminate];destruct want;cbn[negb]in Parsed;[|discriminate].
   destruct(ScanCursorKey.keyEnd b(cursor+1)=?0);[discriminate|].
   destruct(ScanCursorValue.valueAt b cursor(ScanCursorKey.keyEnd b(cursor+1))=?cursor);[discriminate|].
   destruct(fields(ScanFastKey.keyAt b cursor(ScanCursorKey.keyEnd b(cursor+1)-(cursor+1))))as[slot|];[|discriminate].
   destruct(negb(Nat.land seen(mask slot)=?0));[discriminate|].
   destruct(read slot b(ScanCursorValue.valueAt b cursor(ScanCursorKey.keyEnd b(cursor+1)))state)as[next endpoint|tag position];[|discriminate].
   destruct(cursor<?endpoint);[eapply IH;exact Parsed|discriminate].
Qed.
Theorem rule_source_endpoint_bound b start record ending:
 ScanCursorRule.scanRule b start=Success record ending->ending<=length b.
Proof.
 rewrite ScanCursorRule.generic;unfold scanObject;destruct(ScanCursor.byteAt b start=?123);[|discriminate].
 unfold scanLoop;destruct(loopFuel ScanCursorRule.fields 7(length b-S start)b(S start)true 0(mkRuleRec 0 0 0))
 as[result endpoint|tag position]eqn:Loop;cbn[mapResult ScanCursorRule.finish];intro Parsed;[|discriminate].
 injection Parsed as <- <-;eapply object_loop_endpoint_bound;exact Loop.
Qed.
End AguaLFrontInductiveRuleSourceBounds.
Print Assumptions AguaLFrontInductiveRuleSourceBounds.rule_source_endpoint_bound.
