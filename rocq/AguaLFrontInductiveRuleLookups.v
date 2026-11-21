(** Exact source functions used by every actual scalar rule-field call. *)
From Stdlib Require Import Strings.String.
From ConLeche Require Import AguaL AguaLFrontInductiveMemberCode AguaLFrontInductiveSlotCode AguaLFrontInductiveNumCode
 AguaLFrontSlotNatCode AguaLFrontNumEndCode AguaLFrontSkipCode AguaLFrontReadNatCode AguaLFrontInductiveFieldPutCode.
Import AguaL AguaLFrontInductiveMemberCode AguaLFrontInductiveSlotCode AguaLFrontInductiveNumCode
 AguaLFrontSlotNatCode AguaLFrontNumEndCode AguaLFrontSkipCode AguaLFrontReadNatCode AguaLFrontInductiveFieldPutCode.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRuleLookups.
Record IndRuleLookups(p:program):Prop:={
 ruleMemberLookup:lookup p "ind_member"=Some exactIndMember;
 ruleSlotLookup:lookup p "ind_slot"=Some exactIndSlot;
 ruleNumericLookup:lookup p "ind_num"=Some exactIndNum;
 ruleSlotNaturalLookup:lookup p "slot_nat"=Some(exactSlotNat "num_end");
 ruleNumEndLookup:lookup p "num_end"=Some(exactNumEnd "skip_digits");
 ruleDigitsLookup:lookup p "skip_digits"=Some(exactSkip decimalClasses);
 ruleReadNatLookup:lookup p "read_nat"=Some exactReadNat;
 ruleFieldPutLookup:lookup p "fld_put"=Some exactIndFieldPut
}.
End AguaLFrontInductiveRuleLookups.
