(** The complete literal store supplies each projected expression row directly
    from physical discriminator, offset, length and limb/string data. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
 AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralRawPhysical AguaLArenaLiteralRawProjection
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation.
Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaTable
 AguaLArenaLiteralRawRecord AguaLArenaLiteralRawRelation AguaLArenaLiteralRawPhysical AguaLArenaLiteralRawProjection
 AguaLArenaExprGraph AguaLArenaExprPhysical AguaLArenaExprObservation.
Unset Implicit Arguments.
Module AguaLArenaLiteralRawObserved.
Theorem literal_raw_rows_observed m t tb:LiteralRawValid tb->LiteralRawTier m t tb->
 ExprRowsObserved exprLiteral(literalProjectedRows tb)CLit NodeLit m t.
Proof.
 intros Valid[Count[_[_[Fields Rest]]]];split.
 - cbn[literalProjectedRows nodes];rewrite length_map;exact Count.
 - intros i value Row;cbn[literalProjectedRows nodes]in Row;rewrite nth_error_map in Row.
   destruct(nth_error(nodes tb)(Z.to_nat(U i)))as[key|]eqn:At;[|discriminate].
   cbn[option_map]in Row;injection Row as Value;subst value;cbn[exprRecordFields].
   rewrite(literal_raw_record_view _ _ _ _ (Fields i key At)).
   rewrite(literal_raw_valid_meaning tb key Valid (nth_error_In _ _ At));reflexivity.
Qed.
End AguaLArenaLiteralRawObserved.
Print Assumptions AguaLArenaLiteralRawObserved.literal_raw_rows_observed.
