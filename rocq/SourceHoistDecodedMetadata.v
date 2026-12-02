(** UTF-8 decoding retains all declaration names and operation dispatch keys.
    The dependency-reference theorem already covers types and bodies. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax AguaLFrontUtf8Syntax AguaLFrontUtf8Declarations
 SourcePrepareFront SourceUsedConstants SourceUsedConstantsDecoded.
Import ListNotations AguaLFrontUtf8Syntax AguaLFrontUtf8Declarations.
Unset Implicit Arguments.
Module SourceHoistDecodedMetadata.
Theorem info_name before after:decodeInfo before=Some after->ci_name after=ci_name before.
Proof.
 destruct before as[cv|cv value hint|cv|cv caps|cv params fields|cv major minor entries];intro Decode;cbn[decodeInfo]in Decode.
 all:destruct(decodeConstant cv)as[next|]eqn:Cv;cbn[optionBind option_map]in Decode;try discriminate.
 all:try(destruct(decodeExpr value)as[decoded|]eqn:Value;cbn[option_map]in Decode;try discriminate).
 all:try(destruct(optionMapM decodeRule entries)as[decoded|]eqn:Rules;cbn[option_map]in Decode;try discriminate).
 all:injection Decode as <-;cbn[ci_name toConstantVal];exact(proj1(decode_constant_metadata _ _ Cv)).
Qed.
Theorem block_names before after:optionMapM decodeInfo before=Some after->map ci_name after=map ci_name before.
Proof.
 revert after;induction before as[|head rest IH];intros after Decode;cbn[optionMapM]in Decode.
 - injection Decode as <-;reflexivity.
 - destruct(decodeInfo head)as[value|]eqn:Head;cbn[optionBind]in Decode;[|discriminate].
   destruct(optionMapM decodeInfo rest)as[tail|]eqn:Tail;cbn[option_map]in Decode;[|discriminate].
   injection Decode as <-;cbn[map];rewrite(info_name head value Head),(IH tail eq_refl);reflexivity.
Qed.
Theorem names before after:decodeDeclaration before=Some after->decl_names after=decl_names before.
Proof.
 destruct before as[cv|cv value hint|cv value|cv value|kind|entries params|kind cv];intro Decode;cbn[decodeDeclaration]in Decode.
 all:try(destruct(decodeConstant cv)as[next|]eqn:Cv;cbn[optionBind option_map]in Decode;try discriminate).
 all:try(destruct(decodeExpr value)as[decoded|]eqn:Value;cbn[option_map]in Decode;try discriminate).
 all:try(destruct(optionMapM decodeInfo entries)as[decoded|]eqn:Infos;cbn[option_map]in Decode;try discriminate).
 all:injection Decode as <-;cbn[decl_names];try reflexivity;try(exact(block_names entries decoded Infos)).
 all:rewrite(proj1(decode_constant_metadata _ _ Cv));reflexivity.
Qed.
Theorem operation before after:decodeDeclaration before=Some after->
 SourceUsedConstants.operation after=SourceUsedConstants.operation before.
Proof.
 destruct before as[cv|cv value hint|cv value|cv value|kind|entries params|kind cv];intro Decode;cbn[decodeDeclaration]in Decode.
 all:try(destruct(decodeConstant cv)as[next|]eqn:Cv;cbn[optionBind option_map]in Decode;try discriminate).
 all:try(destruct(decodeExpr value)as[decoded|]eqn:Value;cbn[option_map]in Decode;try discriminate).
 all:try(destruct(optionMapM decodeInfo entries)as[decoded|]eqn:Infos;cbn[option_map]in Decode;try discriminate).
 all:injection Decode as <-;cbn[SourceUsedConstants.operation];try reflexivity.
 rewrite(proj1(decode_constant_metadata _ _ Cv));reflexivity.
Qed.
Theorem key before after:decodeDeclaration before=Some after->SourcePrepareFront.key after=SourcePrepareFront.key before.
Proof. intro Decode;unfold SourcePrepareFront.key;rewrite(names _ _ Decode);reflexivity. Qed.
Theorem declares before after:decodeDeclaration before=Some after->forall name,
 SourcePrepareFront.declares name after=SourcePrepareFront.declares name before.
Proof. intros Decode name;unfold SourcePrepareFront.declares;rewrite(names _ _ Decode);reflexivity. Qed.
End SourceHoistDecodedMetadata.
Print Assumptions SourceHoistDecodedMetadata.names.
Print Assumptions SourceHoistDecodedMetadata.operation.
