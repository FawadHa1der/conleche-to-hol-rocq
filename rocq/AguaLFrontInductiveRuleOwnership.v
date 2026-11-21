(** Rule-record ownership and preservation compose across every actual field
    update without changing the workspace header or neighboring objects. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveFieldPutCode AguaLFrontInductiveRuleWrite.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveWorkCode AguaLFrontInductiveWorkBlock AguaLFrontInductiveFieldPutCode AguaLFrontInductiveRuleWrite.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRuleOwnership.
Definition RuleOwned m base:=WorkReady m 71/\WorkBlock m 71 base(W 3).
Record RulePreserved m final base:Prop:={
 rule_preserved_owned:RuleOwned final base;
 rule_preserved_header:readWord final(tier0 71)(W 0)=readWord m(tier0 71)(W 0);
 rule_preserved_frame:WordStoreFrame[71]%nat m final;
 rule_preserved_outside:forall index,U index<U base\/U base+3<=U index->readWord final(tier0 71)index=readWord m(tier0 71)index
}.
Theorem rule_preserved_refl m base:RuleOwned m base->RulePreserved m m base.
Proof. intro Owned;constructor;[exact Owned|reflexivity|apply word_store_refl|intros;reflexivity]. Qed.
Theorem rule_preserved_trans m middle final base:
 RulePreserved m middle base->RulePreserved middle final base->RulePreserved m final base.
Proof.
 intros[FirstOwned FirstHeader FirstFrame FirstOutside][LastOwned LastHeader LastFrame LastOutside].
 constructor;[exact LastOwned|rewrite LastHeader;exact FirstHeader|eapply word_store_trans;[exact FirstFrame|exact LastFrame]|].
 intros index Outside;rewrite LastOutside,FirstOutside by exact Outside;reflexivity.
Qed.
Theorem rule_field_preserved m base offset value:
 RuleOwned m base->U offset<3->RulePreserved m(indFieldMemory m(W 3)base offset value)base.
Proof.
 intros[Ready Block]Offset;destruct(ind_rule_write m base offset value Ready Block Offset)
 as[AfterReady[AfterBlock[Header[Read[Frame[Other Outside]]]]]].
 constructor;[split;assumption|exact Header|exact Frame|exact Outside].
Qed.
End AguaLFrontInductiveRuleOwnership.
Print Assumptions AguaLFrontInductiveRuleOwnership.rule_field_preserved.
