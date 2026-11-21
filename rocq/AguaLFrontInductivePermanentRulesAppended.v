(** Complete previously installed source meanings survive later permanent allocation. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentWords
 AguaLFrontInductivePermanentAppend AguaLFrontInductivePermanentAppendFields AguaLFrontInductivePermanentRule AguaLFrontInductivePermanentRuleFrame AguaLFrontInductivePermanentRuleVector.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentWords
 AguaLFrontInductivePermanentAppend AguaLFrontInductivePermanentAppendFields AguaLFrontInductivePermanentRule AguaLFrontInductivePermanentRuleFrame AguaLFrontInductivePermanentRuleVector.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductivePermanentRulesAppended.
Local Opaque U W add.

Theorem permanent_rule_appended names levels lists graph persistent scratch m final handles nameHandles levelHandles raw q rule:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw->
 PermanentAppended m final->PermanentOwned m q(W 11)->PermanentRuleMeaning levels m q rule->
 PermanentRuleMeaning levels final q rule.
Proof.
 intros Before After Appended Owned Meaning;eapply permanent_rule_meaning_frame;[exact Before|exact After|exact Meaning|].
 intros index Bound;apply(permanent_appended_word _ _ _ _ _ Appended Owned);change(Z.of_nat index<11);lia.
Qed.
Theorem permanent_rules_appended names levels lists graph persistent scratch m final handles nameHandles levelHandles raw base rules:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw->
 PermanentAppended m final->PermanentRuleVector levels m base rules->PermanentRuleVector levels final base rules.
Proof.
 intros Before After Appended Vector index rule Found;destruct(Vector index rule Found)as[Owned Meaning];split.
 - exact(permanent_appended_owned _ _ _ _ Appended Owned).
 - exact(permanent_rule_appended names levels lists graph persistent scratch _ _ handles nameHandles levelHandles raw _ _ Before After Appended Owned Meaning).
Qed.

End AguaLFrontInductivePermanentRulesAppended.
Print Assumptions AguaLFrontInductivePermanentRulesAppended.permanent_rules_appended.
