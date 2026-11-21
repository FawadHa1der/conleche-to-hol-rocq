(** Strict Rule parsing begins at a real opening brace and produces the
    initialized source loop used by the actual object-body simulation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes ScanCursor ScanCursorResult ScanCursorObject ScanCursorRule
 AguaLFrontSourceObjectPrefix AguaLFrontInductiveRuleSourceStep.
Import ListNotations ScanTypes ScanCursorResult AguaLFrontSourceObjectPrefix AguaLFrontInductiveRuleSourceStep.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRuleSourceEntry.
Theorem rule_source_entry b start result ending:
 ScanCursorRule.scanRule b start=Success result ending->start<length b/\
 ruleLoop b(S start)true 0(mkRuleRec 0 0 0)=Some(result,ending).
Proof.
 rewrite ScanCursorRule.generic;unfold ScanCursorObject.scanObject.
 destruct(ScanCursor.byteAt b start=?123)eqn:Brace;[|discriminate].
 assert(Bound:start<length b).
 { destruct(Nat.lt_ge_cases start(length b));[assumption|].
   unfold ScanCursor.byteAt in Brace;rewrite nth_overflow in Brace by assumption;discriminate. }
 unfold ruleLoop;destruct(ScanCursorObject.scanLoop ScanCursorRule.fields 7 b(S start)true 0(mkRuleRec 0 0 0))
 as[record endpoint|tag position]eqn:Loop;cbn[ScanCursorObject.mapResult ScanCursorRule.finish successOnly];intro Parsed;
 [injection Parsed as <- <-;auto|discriminate].
Qed.
End AguaLFrontInductiveRuleSourceEntry.
Print Assumptions AguaLFrontInductiveRuleSourceEntry.rule_source_entry.
