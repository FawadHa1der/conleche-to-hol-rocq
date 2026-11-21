(** The recursive rule loop writes one allocated subrecord at a time. These
    physical frame facts retain the enclosing allocation and its earlier
    prefix; the bounds are derived from the actual 32-bit count guard. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership
 AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentWords
 AguaLFrontInductivePermanentRule AguaLFrontInductivePermanentRuleFrame
 AguaLFrontInductiveRulesGeometry AguaLFrontInductiveRuleVector.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontInductiveWorkBlock AguaLFrontInductivePermanentOwnership
 AguaLFrontInductivePermanentGeometry AguaLFrontInductivePermanentWords
 AguaLFrontInductivePermanentRule AguaLFrontInductivePermanentRuleFrame
 AguaLFrontInductiveRulesGeometry AguaLFrontInductiveRuleVector.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRulesFrame.
Definition PermanentBelow m final bound:=forall address,U address<bound->
 readWord final(tier0 68)address=readWord m(tier0 68)address.
Local Opaque U W add mul.
Theorem permanent_preserved_enclosing m final base size sub width:
 PermanentOwned m base size->PermanentPreserved m final sub width->
 U base<=U sub->U sub+U width<=U base+U size->PermanentPreserved m final base size.
Proof.
 intros Owned Preserved Left Right;constructor.
 - eapply permanent_owned_growth;[exact Owned|exact(proj1(permanent_preserved_owned _ _ _ _ Preserved))|rewrite(permanent_preserved_header _ _ _ _ Preserved);lia].
 - exact(permanent_preserved_header _ _ _ _ Preserved).
 - exact(permanent_preserved_frame _ _ _ _ Preserved).
 - intros address Outside;apply(permanent_preserved_outside _ _ _ _ Preserved);destruct Outside;[left|right];lia.
Qed.
Theorem permanent_below_refl m bound:PermanentBelow m m bound.
Proof. intros address Bound;reflexivity. Qed.
Theorem permanent_below_trans m middle final first last:
 PermanentBelow m middle first->PermanentBelow middle final last->first<=last->PermanentBelow m final first.
Proof. intros Before After Le address Bound;rewrite After by lia;apply Before;exact Bound. Qed.
Theorem rules_write_frame m final base count index:
 U count<4294967296->PermanentOwned m base(mul(W 11)count)->U index<U count->
 PermanentPreserved m final(add base(mul(W 11)index))(W 11)->
 PermanentPreserved m final base(mul(W 11)count)/\PermanentBelow m final(U base+11*U index).
Proof.
 intros Count Owned Index Preserved.
 destruct(rule_subrecord m base count index Count Owned Index)as[Sub[Address Same]].
 split.
 - eapply permanent_preserved_enclosing;[exact Owned|exact Preserved|rewrite Address;pose proof(U_range index);lia|].
   rewrite Address,rule_count_product by exact Count;change(U(W 11))with 11;lia.
 - intros address Bound;apply(permanent_preserved_outside _ _ _ _ Preserved);left;rewrite Address;exact Bound.
Qed.
Theorem permanent_rule_below names levels lists graph persistent scratch m final handles nameHandles levelHandles raw q decoded bound:
 TenSourceState names levels lists graph persistent scratch m handles nameHandles levelHandles raw->
 TenSourceState names levels lists graph persistent scratch final handles nameHandles levelHandles raw->
 PermanentOwned m q(W 11)->PermanentRuleMeaning levels m q decoded->
 PermanentBelow m final bound->U q+11<=bound->PermanentRuleMeaning levels final q decoded.
Proof.
 intros Before After Owned Meaning Prefix Bound.
 eapply permanent_rule_meaning_frame;[exact Before|exact After|exact Meaning|].
 intros index Index;apply Prefix;rewrite permanent_address_add.
 assert(Offset:U(W(Z.of_nat index))=Z.of_nat index)by(apply permanent_offset_unsigned with(size:=W 11);change(U(W 11))with 11;lia).
 rewrite(proj1(work_block_address m 68 q(W 11)(W(Z.of_nat index))(proj1 Owned)(proj2 Owned)ltac:(rewrite Offset;change(U(W 11))with 11;lia))),Offset;lia.
Qed.
Theorem rule_source_address source index:
 U index<4294967296->add source(mul(W 3)index)=ruleAddress source(Z.to_nat(U index)).
Proof.
 intro Bound;unfold ruleAddress;rewrite Z2Nat.id by exact(proj1(U_range index)).
 assert(Product:U(mul(W 3)index)=3*U index).
 { rewrite mul_unsigned;change(U(W 3))with 3;apply Z.mod_small;pose proof(U_range index);unfold wordModulus;lia. }
 change(W(U source+U(mul(W 3)index))=W(U source+3*U index));rewrite Product;reflexivity.
Qed.
End AguaLFrontInductiveRulesFrame.
Print Assumptions AguaLFrontInductiveRulesFrame.rules_write_frame.
Print Assumptions AguaLFrontInductiveRulesFrame.permanent_rule_below.
