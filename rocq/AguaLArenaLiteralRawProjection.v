(** The shared physical literal table projects to mathematical expression rows.
    The valid discriminator invariant excludes the default branch on every row. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaNameGraphExtension
 AguaLArenaExprGraph AguaLArenaLiteralRawRecord AguaLArenaLiteralRawPhysical.
Import ListNotations X64Words AguaLArenaHandle AguaLArenaTable AguaLArenaNameGraphExtension
 AguaLArenaExprGraph AguaLArenaLiteralRawRecord AguaLArenaLiteralRawPhysical.
Unset Implicit Arguments.
Module AguaLArenaLiteralRawProjection.
Definition LiteralRawValid(tb:table literalRawKey(handle ExprKind)word):=
 forall key,In key(nodes tb)->exists value,literalRawValue key=Some value.
Definition literalRawMeaning key:=match literalRawValue key with Some value=>value|None=>ExprNat 0 end.
Definition literalProjectedRows(tb:table literalRawKey(handle ExprKind)word):table exprLiteral(handle ExprKind)word:=
 Table(map literalRawMeaning(nodes tb))(derived tb)(map(fun pair=>(literalRawMeaning(fst pair),snd pair))(entries tb)).
Theorem literal_raw_meaning key value:literalRawValue key=Some value->literalRawMeaning key=value.
Proof. intro Value;unfold literalRawMeaning;now rewrite Value. Qed.
Theorem literal_raw_valid_meaning tb key:LiteralRawValid tb->In key(nodes tb)->literalRawValue key=Some(literalRawMeaning key).
Proof. intros Valid Row;destruct(Valid key Row)as[value Read];rewrite(literal_raw_meaning _ _ Read);exact Read. Qed.
Theorem literal_raw_valid_empty:LiteralRawValid(empty literalRawKey(handle ExprKind)word).
Proof. intros key Row;inversion Row. Qed.
Theorem literal_raw_valid_push tb key dd h value:LiteralRawValid tb->literalRawValue key=Some value->
 LiteralRawValid(push literalRawEq tb key dd h).
Proof.
 intros Valid Value other Row;apply in_app_or in Row;destruct Row as[Old|[Same|Impossible]].
 - exact(Valid other Old).
 - subst other;exists value;exact Value.
 - contradiction.
Qed.
Theorem literal_projected_extends before after:NodesExtend literalRawKey(handle ExprKind)word before after->
 NodesExtend exprLiteral(handle ExprKind)word(literalProjectedRows before)(literalProjectedRows after).
Proof.
 intros Extend i value Row;cbn[literalProjectedRows nodes]in *;rewrite nth_error_map in Row|-*.
 destruct(nth_error(nodes before)i)as[key|]eqn:Old;[|discriminate];rewrite(Extend i key Old);exact Row.
Qed.
End AguaLArenaLiteralRawProjection.
Print Assumptions AguaLArenaLiteralRawProjection.literal_projected_extends.
