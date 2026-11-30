(** UTF-8 decoding changes only string payloads. The exact expression shapes
    consulted by inductive validation, including the final universe, persist. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax ExportC AguaLFrontUtf8Syntax.
Import ListNotations AguaLFrontUtf8Syntax.
Unset Implicit Arguments.
Module AguaLFrontInductiveUtf8Shape.
Definition indResultSort e:=match ExportC.piResult e with ESort level=>Some level|_=>None end.
Theorem decode_inductive_shape raw rich:decodeExpr raw=Some rich->
 ExportC.indPiTeleLen raw=ExportC.indPiTeleLen rich/\ExportC.piSortTeleLen raw=ExportC.piSortTeleLen rich/\
 indResultSort raw=indResultSort rich.
Proof.
 revert rich;induction raw;intros rich Decode;cbn[decodeExpr]in Decode.
 all:try match type of Decode with context[match ?literal with LitNat _=>_|LitStr _=>_ end]=>destruct literal;cbn[decodeExpr]in Decode end.
 all:repeat match type of Decode with
 |context[optionBind ?value ?fn]=>destruct value eqn:?;cbn[optionBind]in Decode;try discriminate Decode
 |context[option_map ?fn ?value]=>destruct value eqn:?;cbn[option_map]in Decode;try discriminate Decode
 end.
 all:injection Decode as Same;subst rich.
 all:cbn[ExportC.indPiTeleLen ExportC.piSortTeleLen indResultSort ExportC.piResult].
 all:try(split;[reflexivity|split;reflexivity]).
 destruct(IHraw2 e0 eq_refl)as[Length[Sort Result]].
 split;[now rewrite Length|split;[now rewrite Sort|]].
 unfold indResultSort in *;cbn[ExportC.piResult];exact Result.
Qed.
End AguaLFrontInductiveUtf8Shape.
Print Assumptions AguaLFrontInductiveUtf8Shape.decode_inductive_shape.
