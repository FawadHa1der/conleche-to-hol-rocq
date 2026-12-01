(** Declaration metadata is unchanged by the checked UTF-8 interpretation.
    This lets retained raw rows and decoded inductive rows use one name test. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax AguaLFrontUtf8Syntax AguaLFrontUtf8Declarations.
Import ListNotations AguaLFrontUtf8Syntax AguaLFrontUtf8Declarations.
Unset Implicit Arguments.
Module AguaLDeclDecodedNames.
Theorem decode_info_name before after:decodeInfo before=Some after->ci_name before=ci_name after.
Proof.
 intro Decode;destruct before as[cv|cv value hint|cv|cv caps|cv params fields|cv major minor rules];cbn[decodeInfo]in Decode;
 destruct(decodeConstant cv)as[decoded|]eqn:Cv;cbn[option_map optionBind]in Decode;try discriminate.
 all:repeat match type of Decode with
 |context[decodeExpr ?value]=>destruct(decodeExpr value)eqn:Expr;cbn[option_map optionBind]in Decode;try discriminate
 |context[optionMapM decodeRule ?rules]=>destruct(optionMapM decodeRule rules)eqn:Rules;cbn[option_map optionBind]in Decode;try discriminate
 end.
 all:injection Decode as Same;subst after;cbn[ci_name];symmetry;exact(proj1(decode_constant_metadata cv decoded Cv)).
Qed.
Theorem decode_info_list_names before:
 forall after,optionMapM decodeInfo before=Some after->map ci_name before=map ci_name after.
Proof.
 induction before as[|head before IH];intros after Decode.
 - cbn[optionMapM]in Decode;injection Decode as Same;subst after;reflexivity.
 - cbn[optionMapM]in Decode;destruct(decodeInfo head)as[item|]eqn:Head;cbn[optionBind]in Decode;[|discriminate].
   destruct(optionMapM decodeInfo before)as[rest|]eqn:Tail;cbn[option_map]in Decode;[|discriminate].
   injection Decode as Same;subst after;cbn[map];f_equal;[exact(decode_info_name head item Head)|exact(IH rest eq_refl)].
Qed.
Theorem decode_declaration_names before after:
 decodeDeclaration before=Some after->decl_names before=decl_names after.
Proof.
 intro Decode;destruct before as[cv|cv value hint|cv value|cv value|kind|block params|kind cv];cbn[decodeDeclaration]in Decode.
 all:repeat match type of Decode with
 |context[decodeConstant ?cv]=>destruct(decodeConstant cv)eqn:Cv;cbn[option_map optionBind]in Decode;try discriminate
 |context[decodeExpr ?value]=>destruct(decodeExpr value)eqn:Expr;cbn[option_map optionBind]in Decode;try discriminate
 |context[optionMapM decodeInfo ?block]=>destruct(optionMapM decodeInfo block)eqn:Block;cbn[option_map optionBind]in Decode;try discriminate
 end.
 all:injection Decode as Same;subst after;cbn[decl_names];try reflexivity.
 all:try match goal with Cv:decodeConstant ?before=Some ?after|-_=>rewrite(proj1(decode_constant_metadata before after Cv));reflexivity end.
 eapply decode_info_list_names;exact Block.
Qed.
End AguaLDeclDecodedNames.
Print Assumptions AguaLDeclDecodedNames.decode_declaration_names.
