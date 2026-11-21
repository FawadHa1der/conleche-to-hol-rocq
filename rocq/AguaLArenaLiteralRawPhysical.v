(** Exact shared literal records have the existing concrete expression
    interpretation. Both natural limbs and string bytes use actual pool data. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaExprGraph AguaLArenaExprPhysical
 AguaLArenaNamePoolBytes AguaLArenaPoolReadback AguaLFrontNatDecSource AguaLArenaLiteralRawRecord.
Import ListNotations X64Words AguaL AguaLArenaSchema AguaLArenaSchemas AguaLArenaExprGraph AguaLArenaExprPhysical
 AguaLArenaNamePoolBytes AguaLArenaPoolReadback AguaLFrontNatDecSource AguaLArenaLiteralRawRecord.
Unset Implicit Arguments.
Module AguaLArenaLiteralRawPhysical.
Definition literalRawValue(key:literalRawKey):option exprLiteral:=
 if eqb(fst key)(W 0)then Some(ExprNat(exprLimbValue(snd key)))else
 if eqb(fst key)(W 1)then Some(ExprString(map natWord(snd key)))else None.
Theorem literal_raw_record_view m t i key:LiteralRawRecord m t i key->physicalExprLiteral m t i=literalRawValue key.
Proof.
 intros[Kind[Words Hash]];unfold physicalExprLiteral,literalRawValue;rewrite Kind.
 rewrite <-expr_pool_words_equal,name_pool_bytes_words,Words;reflexivity.
Qed.
Theorem literal_raw_nat_view m t i xs:LiteralRawRecord m t i(W 0,xs)->physicalExprLiteral m t i=Some(ExprNat(exprLimbValue xs)).
Proof. intro Record;rewrite(literal_raw_record_view _ _ _ _ Record);reflexivity. Qed.
Theorem literal_raw_string_view m t i xs:LiteralRawRecord m t i(W 1,xs)->physicalExprLiteral m t i=Some(ExprString(map natWord xs)).
Proof. intro Record;rewrite(literal_raw_record_view _ _ _ _ Record);reflexivity. Qed.
End AguaLArenaLiteralRawPhysical.
Print Assumptions AguaLArenaLiteralRawPhysical.literal_raw_record_view.
