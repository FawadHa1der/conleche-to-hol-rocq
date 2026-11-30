(** Every constructor setter preserves the complete parser-derived limits,
    including optional fields and their absent defaults. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import ScanTypes Scan AguaLFrontInductiveCtorStored AguaLFrontInductiveCtorSourceSlots
 AguaLFrontInductiveCtorSimpleSlots AguaLFrontInductiveCtorValues AguaLFrontInductiveCtorSimpleValues AguaLFrontInductiveCtorLimits.
Import ListNotations ScanTypes AguaLFrontInductiveCtorStored AguaLFrontInductiveCtorSourceSlots
 AguaLFrontInductiveCtorSimpleSlots AguaLFrontInductiveCtorValues AguaLFrontInductiveCtorSimpleValues AguaLFrontInductiveCtorLimits.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveCtorLimitsSetters.
Theorem ctor_limits_natural seen record index value:
 CtorNaturalIndex index->CtorLimitsSeen seen record->Z.of_nat value<1000000000000000000->
 CtorLimitsSeen(Nat.lor seen(2^index))(ctorNaturalSet record index value).
Proof.
 intros Index Seen Bound;apply ctor_limits_update with(record:=record);[exact Seen|rewrite ctor_natural_field_value by exact Index;exact Bound|].
 intros other Limit Different;apply ctor_natural_field_other;assumption.
Qed.
Theorem ctor_limits_optional seen record index value:
 (index<2)%nat->CtorLimitsSeen seen record->Z.of_nat value<1000000000000000000->
 CtorLimitsSeen(Nat.lor seen(2^index))(ctorOptionalSet record index value).
Proof.
 intros Index Seen Bound;apply ctor_limits_update with(record:=record);[exact Seen|rewrite ctor_optional_field_value by exact Index;exact Bound|].
 intros other Limit Different;apply ctor_optional_field_other;assumption.
Qed.
Theorem ctor_limits_boolean seen record flag:
 CtorLimitsSeen seen record->CtorLimitsSeen(Nat.lor seen 4)(Scan.set_ctorIsUnsafe flag record).
Proof.
 intro Seen;change(CtorLimitsSeen(Nat.lor seen(2^2))(Scan.set_ctorIsUnsafe flag record)).
 apply ctor_limits_update with(record:=record);[exact Seen|exact I|intros;apply ctor_boolean_field_other;lia].
Qed.
Theorem ctor_limits_parameters seen record values:
 CtorLimitsSeen seen record->CtorLimitsSeen(Nat.lor seen 8)(ctorParametersSet record values).
Proof.
 intro Seen;change(CtorLimitsSeen(Nat.lor seen(2^3))(ctorParametersSet record values)).
 apply ctor_limits_update with(record:=record);[exact Seen|exact I|intros;apply ctor_parameters_field_other;lia].
Qed.
End AguaLFrontInductiveCtorLimitsSetters.
Print Assumptions AguaLFrontInductiveCtorLimitsSetters.ctor_limits_optional.
