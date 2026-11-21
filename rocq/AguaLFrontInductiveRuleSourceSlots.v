(** The strict source rule parser and the actual scalar dispatch use the
    same three keys, indices, masks, and source record updates. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat.
From ConLeche Require Import X64Words ScanTypes ScanCursorRule ScanCursorObject ScanCursorObjectReaders
 AguaLFrontKeyOracle AguaLFrontInductiveSlotCode AguaLFrontInductiveRuleSlots AguaLFrontInductiveRuleSeen.
Import ListNotations X64Words ScanTypes AguaLFrontKeyOracle AguaLFrontInductiveSlotCode
 AguaLFrontInductiveRuleSlots AguaLFrontInductiveRuleSeen.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRuleSourceSlots.
Definition ruleKeyIndex(key:Key):option nat:=match key with
 |kCtor=>Some 0%nat|kNfields=>Some 1%nat|kRhs=>Some 2%nat|_=>None end.
Theorem rule_source_fields key:ScanCursorRule.fields key=match ruleKeyIndex key with
 |Some index=>Some(ScanCursorObject.slotOf(2^index)ScanCursorObjectReaders.natural(fun value record=>ruleSet record index value))
 |None=>None end.
Proof. destruct key;reflexivity. Qed.
Theorem rule_source_slot key index:ruleKeyIndex key=Some index->(index<3)%nat/\
 indSlotValues(W 3)(W(Z.of_nat(keyCode key)))=[W 1;W(Z.of_nat index);W 0].
Proof.
 destruct key;cbn[ruleKeyIndex];intro Equal;try discriminate;injection Equal as <-.
 all:split;[repeat constructor|vm_compute;reflexivity].
Qed.
End AguaLFrontInductiveRuleSourceSlots.
Print Assumptions AguaLFrontInductiveRuleSourceSlots.rule_source_slot.
