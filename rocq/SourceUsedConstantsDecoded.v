(** The declaration decoder preserves dependency references through every
    type, value, inductive member and recursor RHS; only literals change. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax AguaLFrontUtf8Syntax AguaLFrontUtf8Declarations
 SourceUsedConstantsReferences SourceUsedConstantsSequence SourceUsedConstantsDeclarations SourceUsedConstantsUtf8.
Import ListNotations AguaLFrontUtf8Syntax AguaLFrontUtf8Declarations
 SourceUsedConstantsReferences SourceUsedConstantsSequence SourceUsedConstantsDeclarations.
Unset Implicit Arguments.
Module SourceUsedConstantsDecoded.
Theorem constant before after:decodeConstant before=Some after->references(cv_type after)=references(cv_type before).
Proof. intro Decode;exact(SourceUsedConstantsUtf8.expression _ _(proj2(proj2(decode_constant_metadata _ _ Decode)))). Qed.
Theorem rule before after:decodeRule before=Some after->references(rr_rhs after)=references(rr_rhs before).
Proof.
 intro Decode;destruct(decode_rule_metadata _ _ Decode)as[_[_[_[_[_[_ Decoded]]]]]].
 exact(SourceUsedConstantsUtf8.expression _ _ Decoded).
Qed.
Theorem rules before after:optionMapM decodeRule before=Some after->referencesMany(map rr_rhs after)=referencesMany(map rr_rhs before).
Proof.
 revert after;induction before as[|head rest IH];intros after Decode;cbn[optionMapM]in Decode.
 - injection Decode as <-;reflexivity.
 - destruct(decodeRule head)as[value|]eqn:Head;cbn[optionBind]in Decode;[|discriminate].
   destruct(optionMapM decodeRule rest)as[tail|]eqn:Tail;cbn[option_map]in Decode;[|discriminate].
   injection Decode as <-;cbn[map referencesMany concat];rewrite(rule head value Head).
   change(references(rr_rhs head)++referencesMany(map rr_rhs tail)=references(rr_rhs head)++referencesMany(map rr_rhs rest)).
   rewrite(IH tail eq_refl);reflexivity.
Qed.
Theorem info before after:decodeInfo before=Some after->referencesMany(infoExpressions after)=referencesMany(infoExpressions before).
Proof.
 destruct before as[cv|cv value hint|cv|cv caps|cv params fields|cv major minor entries];intro Decode;cbn[decodeInfo]in Decode.
 all:destruct(decodeConstant cv)as[next|]eqn:Cv;cbn[optionBind option_map]in Decode;try discriminate.
 all:try(destruct(decodeExpr value)as[decoded|]eqn:Value;cbn[option_map]in Decode;try discriminate).
 all:try(destruct(optionMapM decodeRule entries)as[decoded|]eqn:Rules;cbn[option_map]in Decode;try discriminate).
 all:injection Decode as <-;cbn[infoExpressions toConstantVal referencesMany map concat];rewrite(constant cv next Cv).
 all:try reflexivity.
 change(references(cv_type cv)++referencesMany(map rr_rhs decoded)=references(cv_type cv)++referencesMany(map rr_rhs entries)).
 rewrite(rules entries decoded Rules);reflexivity.
Qed.
Theorem block before after:optionMapM decodeInfo before=Some after->
 referencesMany(concat(map infoExpressions after))=referencesMany(concat(map infoExpressions before)).
Proof.
 revert after;induction before as[|head rest IH];intros after Decode;cbn[optionMapM]in Decode.
 - injection Decode as <-;reflexivity.
 - destruct(decodeInfo head)as[value|]eqn:Head;cbn[optionBind]in Decode;[|discriminate].
   destruct(optionMapM decodeInfo rest)as[tail|]eqn:Tail;cbn[option_map]in Decode;[|discriminate].
   injection Decode as <-;cbn[map concat].
   unfold referencesMany;rewrite !map_app,!concat_app.
   change(referencesMany(infoExpressions value)++referencesMany(concat(map infoExpressions tail))=
   referencesMany(infoExpressions head)++referencesMany(concat(map infoExpressions rest))).
   rewrite(info head value Head),(IH tail eq_refl);reflexivity.
Qed.
Theorem declaration before after:decodeDeclaration before=Some after->
 referencesMany(declarationExpressions after)=referencesMany(declarationExpressions before).
Proof.
 destruct before as[cv|cv value hint|cv value|cv value|kind|entries params|kind cv];intro Decode;cbn[decodeDeclaration]in Decode.
 all:try(destruct(decodeConstant cv)as[next|]eqn:Cv;cbn[optionBind option_map]in Decode;try discriminate).
 all:try(destruct(decodeExpr value)as[decoded|]eqn:Value;cbn[option_map]in Decode;try discriminate).
 all:try(destruct(optionMapM decodeInfo entries)as[decoded|]eqn:Infos;cbn[option_map]in Decode;try discriminate).
 all:injection Decode as <-;cbn[declarationExpressions];try reflexivity.
 all:try(exact(block entries decoded Infos)).
 all:cbn[referencesMany map concat];rewrite(constant cv next Cv);try reflexivity.
 all:rewrite(SourceUsedConstantsUtf8.expression _ _ Value);reflexivity.
Qed.
End SourceUsedConstantsDecoded.
Print Assumptions SourceUsedConstantsDecoded.declaration.
