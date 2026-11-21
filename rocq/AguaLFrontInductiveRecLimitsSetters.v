(** Every strict recursor field update transports parser-derived limits;
    duplicate-field rejection and the required mask remain in the object loop. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words ScanTypes Scan AguaLFrontInductiveRecStored AguaLFrontInductiveRecSourceSlots
 AguaLFrontInductiveRecValues AguaLFrontInductiveRecPointerValues AguaLFrontInductiveRecRulesValues AguaLFrontInductiveRecLimits.
Import ListNotations X64Words ScanTypes AguaLFrontInductiveRecStored AguaLFrontInductiveRecSourceSlots
 AguaLFrontInductiveRecValues AguaLFrontInductiveRecPointerValues AguaLFrontInductiveRecRulesValues AguaLFrontInductiveRecLimits.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveRecLimitsSetters.
Theorem rec_limits_natural seen record index value:
 RecNaturalIndex index->RecLimitsSeen seen record->Z.of_nat value<1000000000000000000->
 RecLimitsSeen(Nat.lor seen(2^index))(recNaturalSet record index value).
Proof.
 intros Index Seen Bound;apply rec_limits_update with(record:=record);[destruct Index as[->|[->|[->|[->|[->| ->]]]]];lia|exact Seen|rewrite rec_natural_field_value by exact Index;exact Bound|].
 intros other Limit Different;apply rec_natural_field_other;assumption.
Qed.
Theorem rec_limits_boolean seen record index value:
 (index=1%nat\/index=2%nat)->RecLimitsSeen seen record->RecLimitsSeen(Nat.lor seen(2^index))(recBooleanSet record index value).
Proof.
 intros Index Seen;apply rec_limits_update with(record:=record);[destruct Index as[->| ->];lia|exact Seen|rewrite rec_boolean_field_value by exact Index;exact I|].
 intros other Limit Different;apply rec_boolean_field_other;assumption.
Qed.
Theorem rec_limits_parameters seen record values:
 RecLimitsSeen seen record->RecLimitsSeen(Nat.lor seen 8)(recParametersSet record values).
Proof.
 intro Seen;change(RecLimitsSeen(Nat.lor seen(2^3))(recParametersSet record values)).
 apply rec_limits_update with(record:=record);[lia|exact Seen|exact I|intros;apply rec_parameters_field_other;lia].
Qed.
Theorem rec_limits_ignored seen record:
 RecLimitsSeen seen record->RecLimitsSeen(Nat.lor seen 1)record.
Proof. intro Seen;change(RecLimitsSeen(Nat.lor seen(2^0))record);apply rec_limits_update with(record:=record);[lia|exact Seen|exact I|intros;reflexivity]. Qed.
Theorem rec_limits_rules seen record values:
 RecLimitsSeen seen record->Z.of_nat(List.length values)<wordModulus->RecLimitsSeen(Nat.lor seen 512)(Scan.set_recRules values record).
Proof.
 intros Seen Bound;change(RecLimitsSeen(Nat.lor seen(2^9))(Scan.set_recRules values record)).
 apply rec_limits_update with(record:=record);[lia|exact Seen|exact Bound|intros;apply rec_rules_field_other;lia].
Qed.
End AguaLFrontInductiveRecLimitsSetters.
Print Assumptions AguaLFrontInductiveRecLimitsSetters.rec_limits_natural.
