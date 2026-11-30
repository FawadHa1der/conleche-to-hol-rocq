(** Every strict type field update transports parser-derived limits;
    duplicate-field rejection and the required mask remain in the object loop. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words ScanTypes Scan AguaLFrontInductiveTypeStored AguaLFrontInductiveTypeSourceSlots
 AguaLFrontInductiveTypeValues AguaLFrontInductiveTypePointerValues AguaLFrontInductiveTypeIdsValues AguaLFrontInductiveTypeLimits.
Import ListNotations X64Words ScanTypes AguaLFrontInductiveTypeStored AguaLFrontInductiveTypeSourceSlots
 AguaLFrontInductiveTypeValues AguaLFrontInductiveTypePointerValues AguaLFrontInductiveTypeIdsValues AguaLFrontInductiveTypeLimits.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontInductiveTypeLimitsSetters.
Theorem type_limits_natural seen record index value:
 TypeNaturalIndex index->TypeLimitsSeen seen record->Z.of_nat value<1000000000000000000->
 TypeLimitsSeen(Nat.lor seen(2^index))(typeNaturalSet record index value).
Proof.
 intros Index Seen Bound;apply type_limits_update with(record:=record);[destruct Index as[->|[->|[->|[->| ->]]]];lia|exact Seen|rewrite type_natural_field_value by exact Index;exact Bound|].
 intros other Limit Different;apply type_natural_field_other;assumption.
Qed.
Theorem type_limits_boolean seen record index value:
 (index=2%nat\/index=3%nat\/index=4%nat)->TypeLimitsSeen seen record->TypeLimitsSeen(Nat.lor seen(2^index))(typeBooleanSet record index value).
Proof.
 intros Index Seen;apply type_limits_update with(record:=record);[destruct Index as[->|[->| ->]];lia|exact Seen|rewrite type_boolean_field_value by exact Index;exact I|].
 intros other Limit Different;apply type_boolean_field_other;assumption.
Qed.
Theorem type_limits_parameters seen record values:
 TypeLimitsSeen seen record->TypeLimitsSeen(Nat.lor seen 32)(typeParametersSet record values).
Proof.
 intro Seen;change(TypeLimitsSeen(Nat.lor seen(2^5))(typeParametersSet record values)).
 apply type_limits_update with(record:=record);[lia|exact Seen|exact I|intros;apply type_parameters_field_other;lia].
Qed.
Theorem type_limits_ignored seen record:
 TypeLimitsSeen seen record->TypeLimitsSeen(Nat.lor seen 1)record.
Proof. intro Seen;change(TypeLimitsSeen(Nat.lor seen(2^0))record);apply type_limits_update with(record:=record);[lia|exact Seen|exact I|intros;reflexivity]. Qed.
Theorem type_limits_ids seen record values:
 TypeLimitsSeen seen record->TypeLimitsSeen(Nat.lor seen 2)(Scan.set_typeCtors values record).
Proof.
 intro Seen;change(TypeLimitsSeen(Nat.lor seen(2^1))(Scan.set_typeCtors values record)).
 apply type_limits_update with(record:=record);[lia|exact Seen|exact I|intros;apply type_ids_field_other;lia].
Qed.
End AguaLFrontInductiveTypeLimitsSetters.
Print Assumptions AguaLFrontInductiveTypeLimitsSetters.type_limits_natural.
