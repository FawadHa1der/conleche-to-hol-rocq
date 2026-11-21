(** Earlier permanent rules survive a later disjoint rule installation.
    Physical separation is checked using allocated no-wrap field addresses. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentWords
 AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentRule AguaLFrontInductivePermanentRuleFrame
 AguaLFrontInductivePermanentRuleVector.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentWords
 AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentRule AguaLFrontInductivePermanentRuleFrame
 AguaLFrontInductivePermanentRuleVector.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductivePermanentRuleLifetime.
Local Opaque U W add.
Theorem permanent_rule_before names levels lists graph persistent scratch m final handles nameHandles levelHandles raw previous q rule:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw->
 PermanentOwned m previous(W 11)->PermanentRuleMeaning levels m previous rule->
 U previous+11<=U q->PermanentPreserved m final q(W 11)->
 PermanentOwned final previous(W 11)/\PermanentRuleMeaning levels final previous rule.
Proof.
 intros State After Owned Meaning Before Preserved.
 split.
 - eapply permanent_owned_growth;[exact Owned|exact(proj1(permanent_preserved_owned _ _ _ _ Preserved))|rewrite(permanent_preserved_header _ _ _ _ Preserved);lia].
 - eapply permanent_rule_meaning_frame;[exact State|exact After|exact Meaning|].
   intros index Bound;apply(permanent_preserved_outside _ _ _ _ Preserved);left.
   rewrite permanent_address_add.
   assert(Index:U(W(Z.of_nat index))<U(W 11)).
   { rewrite permanent_offset_unsigned with(size:=W 11);change(U(W 11))with 11;lia. }
   rewrite(proj1(work_block_address m 68 previous(W 11)(W(Z.of_nat index))(proj1 Owned)(proj2 Owned)Index)).
   change(U(W 11))with 11 in Index;lia.
Qed.
Theorem permanent_rule_vector_before names levels lists graph persistent scratch m final handles nameHandles levelHandles raw base q rules:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw->
 PermanentRuleVector levels m base rules->PermanentPreserved m final q(W 11)->
 (forall index,(index<List.length rules)%nat->U(permanentRuleAddress base index)+11<=U q)->
 PermanentRuleVector levels final base rules.
Proof.
 intros State After Vector Preserved Before index rule Found;destruct(Vector index rule Found)as[Owned Meaning].
 apply(permanent_rule_before names levels lists graph persistent scratch m final handles nameHandles levelHandles raw _ q rule State After Owned Meaning);[apply Before;apply nth_error_Some;rewrite Found;discriminate|exact Preserved].
Qed.
End AguaLFrontInductivePermanentRuleLifetime.
Print Assumptions AguaLFrontInductivePermanentRuleLifetime.permanent_rule_vector_before.
