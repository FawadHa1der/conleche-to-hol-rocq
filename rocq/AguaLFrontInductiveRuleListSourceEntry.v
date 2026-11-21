(** The strict source rule-list entry supplies the initialized empty list
    state and a real opening bracket for the original ind_list simulation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes ScanCursor ScanCursorResult ScanCursorList ScanCursorRuleList
 AguaLFrontSourceObjectPrefix AguaLFrontInductiveRuleListSource.
Import ListNotations ScanTypes ScanCursorResult AguaLFrontSourceObjectPrefix AguaLFrontInductiveRuleListSource.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRuleListSourceEntry.
Theorem rule_list_source_entry b start records ending:
 ScanCursorRuleList.scanRules b start=Success records ending->start<length b/\
 ruleListLoop b(S start)[]true=Some(records,ending).
Proof.
 unfold ScanCursorRuleList.scanRules;destruct(ScanCursor.byteAt b start=?91)eqn:Bracket;[|discriminate].
 assert(Inside:start<length b).
 { destruct(Nat.lt_ge_cases start(length b));[assumption|].
   unfold ScanCursor.byteAt in Bracket;rewrite nth_overflow in Bracket by assumption;discriminate. }
 unfold ScanCursorRuleList.scanRuleListLoop;rewrite ScanCursorRuleList.loop_spec.
 intro Parsed;split;[exact Inside|unfold ruleListLoop,ScanCursorList.scanListLoop;rewrite Parsed;reflexivity].
Qed.
End AguaLFrontInductiveRuleListSourceEntry.
Print Assumptions AguaLFrontInductiveRuleListSourceEntry.rule_list_source_entry.
