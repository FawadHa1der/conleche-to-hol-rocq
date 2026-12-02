(** UTF-8 decoding changes string-literal values while preserving every
    constant/projection reference and the source traversal order. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax Scan AguaLFrontUtf8Syntax SourceUsedConstantsReferences.
Import ListNotations AguaLFrontUtf8Syntax SourceUsedConstantsReferences.
Unset Implicit Arguments.
Module SourceUsedConstantsUtf8.
Theorem expression before after:decodeExpr before=Some after->references after=references before.
Proof.
 revert after;induction before;intros after Decode;cbn[decodeExpr]in Decode.
 all:repeat match type of Decode with
 |context[decodeExpr ?child]=>destruct(decodeExpr child)eqn:?;cbn[optionBind option_map]in Decode;try discriminate
 end.
 all:try(destruct l;cbn[decodeExpr]in Decode).
 all:repeat match type of Decode with
 |context[Scan.decodeUTF8 ?bytes]=>destruct(Scan.decodeUTF8 bytes)eqn:?;cbn[option_map]in Decode;try discriminate
 end.
 all:injection Decode as Same;subst after;cbn[references].
 all:repeat match goal with IH:forall after,Some ?value=Some after->references after=?rhs|-_=>rewrite(IH value eq_refl);clear IH end.
 all:reflexivity.
Qed.
End SourceUsedConstantsUtf8.
Print Assumptions SourceUsedConstantsUtf8.expression.
