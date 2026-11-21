(** Appended CV parameters and disjoint permanent record updates retain every
    earlier installed rule and its full source interpretation. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry
 AguaLFrontInductivePermanentExtension AguaLFrontInductivePermanentWords AguaLFrontInductivePermanentRule
 AguaLFrontInductivePermanentRuleFrame AguaLFrontInductivePermanentRuleVector.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentGeometry
 AguaLFrontInductivePermanentExtension AguaLFrontInductivePermanentWords AguaLFrontInductivePermanentRule
 AguaLFrontInductivePermanentRuleFrame AguaLFrontInductivePermanentRuleVector.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductivePermanentRuleExtension.
Local Opaque U W add.
Theorem permanent_preserved_extended m final q size:
 PermanentPreserved m final q size->PermanentExtension m final q size.
Proof.
 intro Preserved;constructor;[exact(permanent_preserved_owned _ _ _ _ Preserved)|rewrite(permanent_preserved_header _ _ _ _ Preserved);lia|exact(permanent_preserved_frame _ _ _ _ Preserved)|].
 intros address Bounds Outside;apply(permanent_preserved_outside _ _ _ _ Preserved);exact Outside.
Qed.
Theorem permanent_rule_extended names levels lists graph persistent scratch m final handles nameHandles levelHandles raw q size base rule:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw->
 PermanentOwned m base(W 11)->PermanentRuleMeaning levels m base rule->PermanentExtension m final q size->
 (U base+11<=U q\/U q+U size<=U base)->
 PermanentOwned final base(W 11)/\PermanentRuleMeaning levels final base rule.
Proof.
 intros Before After Owned Meaning Extension Apart;split.
 - eapply permanent_owned_growth;[exact Owned|exact(proj1(permanent_extended_owned _ _ _ _ Extension))|exact(permanent_extended_growth _ _ _ _ Extension)].
 - eapply permanent_rule_meaning_frame;[exact Before|exact After|exact Meaning|].
   intros index Index;rewrite permanent_address_add.
   assert(Offset:U(W(Z.of_nat index))=Z.of_nat index)by(apply permanent_offset_unsigned with(size:=W 11);change(U(W 11))with 11;lia).
   destruct(work_block_address m 68 base(W 11)(W(Z.of_nat index))(proj1 Owned)(proj2 Owned)ltac:(rewrite Offset;change(U(W 11))with 11;lia))as[Address[[Positive Within]Bound]].
   apply(permanent_extended_prefix _ _ _ _ Extension).
   + split;assumption.
   + rewrite Address,Offset;destruct Apart as[Left|Right];[left|right];lia.
Qed.
Theorem permanent_rule_vector_extended names levels lists graph persistent scratch m final handles nameHandles levelHandles raw q size base rules:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw->
 PermanentRuleVector levels m base rules->PermanentExtension m final q size->
 (forall index,(index<List.length rules)%nat->
 U(permanentRuleAddress base index)+11<=U q\/U q+U size<=U(permanentRuleAddress base index))->
 PermanentRuleVector levels final base rules.
Proof.
 intros Before After Vector Extension Apart index rule Found;destruct(Vector index rule Found)as[Owned Meaning].
 eapply permanent_rule_extended;[exact Before|exact After|exact Owned|exact Meaning|exact Extension|apply Apart;apply nth_error_Some;rewrite Found;discriminate].
Qed.
End AguaLFrontInductivePermanentRuleExtension.
Print Assumptions AguaLFrontInductivePermanentRuleExtension.permanent_rule_vector_extended.
