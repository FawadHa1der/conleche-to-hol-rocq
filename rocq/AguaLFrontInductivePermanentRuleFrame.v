(** Complete permanent rule meanings survive later stores that retain their
    eleven physical words and preserve the frontend name/expression state. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontDeclMeaningFrame AguaLFrontInductivePermanentWords AguaLFrontInductivePermanentRule.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontDeclMeaningFrame AguaLFrontInductivePermanentWords AguaLFrontInductivePermanentRule.
Unset Implicit Arguments.
Module AguaLFrontInductivePermanentRuleFrame.
Theorem permanent_rule_meaning_frame names levels lists graph persistent scratch m final handles nameHandles levelHandles raw q decoded:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw->
 PermanentRuleMeaning levels m q decoded->
 (forall index,(index<11)%nat->readWord final(tier0 68)(permanentAddress q index)=readWord m(tier0 68)(permanentAddress q index))->
 PermanentRuleMeaning levels final q decoded.
Proof.
 intros Before After(nh&fields&eh&name&rhs&Fields&Name&Rhs&Decode)Cells.
 exists nh,fields,eh,name,rhs;split;[intros index Bound;rewrite Cells by exact Bound;apply Fields;exact Bound|split].
 - exact(declaration_name_frame names levels lists graph persistent scratch _ _ handles nameHandles levelHandles raw Before After nh name Name).
 - split;[exact(declaration_expression_frame names levels lists graph persistent scratch _ _ handles nameHandles levelHandles raw Before After eh rhs Rhs)|exact Decode].
Qed.
End AguaLFrontInductivePermanentRuleFrame.
Print Assumptions AguaLFrontInductivePermanentRuleFrame.permanent_rule_meaning_frame.
