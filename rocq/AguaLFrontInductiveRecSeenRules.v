(** The original nested rule vector and its publication advance the complete
    recursor seen invariant while retaining every other accepted source field. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame Scan
 AguaLFrontInductiveRuleVector AguaLFrontInductiveRecStored AguaLFrontInductiveRecOffsetWords
 AguaLFrontInductiveRecRulesValues AguaLFrontInductiveRecMixedTransport.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLWordStoreFrame
 AguaLFrontInductiveRuleVector AguaLFrontInductiveRecStored AguaLFrontInductiveRecOffsetWords
 AguaLFrontInductiveRecRulesValues AguaLFrontInductiveRecMixedTransport.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecSeenRules.
Local Opaque U W add.
Theorem rec_seen_rules m final base seen record vector values:
 RecSeen m base seen record->WordStoreFrame[70;71]%nat m final->
 readWord final(tier0 70)(add base(W 9))=vector->
 readWord final(tier0 70)(add base(W 10))=W(Z.of_nat(List.length values))->RuleVector final vector values->
 (forall other,U other<9->readWord final(tier0 70)(add base other)=readWord m(tier0 70)(add base other))->
 RecSeen final base(Nat.lor seen 512)(Scan.set_recRules values record).
Proof.
 intros Seen Frame Pointer Count Vector Other field Bound Bit.
 destruct(Nat.eq_dec field 9)as[Same|Different].
 - subst field;unfold RecFieldStored;rewrite rec_rules_field_value;exists vector;split;[exact Pointer|split;assumption].
 - change(Nat.testbit(Nat.lor seen(2^9))field=true)in Bit.
   rewrite Nat.lor_spec,rec_mask_bit in Bit by lia.
   assert(DiffBit:Nat.eqb 9 field=false)by(apply Nat.eqb_neq;lia);rewrite DiffBit,Bool.orb_false_r in Bit.
   specialize(Seen field Bound Bit);unfold RecFieldStored;rewrite rec_rules_field_other by assumption;fold(RecFieldStored final base field record).
   destruct field as[|field];[exact I|].
   eapply rec_field_mixed_transport;[exact Bound|exact Different|exact Frame| |exact Seen].
   apply Other;rewrite rec_offset_word;pose proof(rec_rules_offset_other(Datatypes.S field)ltac:(lia)Different);lia.
Qed.
End AguaLFrontInductiveRecSeenRules.
Print Assumptions AguaLFrontInductiveRecSeenRules.rec_seen_rules.
