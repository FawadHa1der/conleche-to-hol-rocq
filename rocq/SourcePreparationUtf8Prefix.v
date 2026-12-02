(** Split physical UTF-8 rows at the exact decoded prelude boundary, then
    transport the complete source preparation through decoding. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax SourcePreparation SourceHoistDecodedIndex SourcePreparationUtf8.
Import ListNotations SourceHoistDecodedIndex.
Unset Implicit Arguments.
Module SourcePreparationUtf8Prefix.
Theorem split_rows prefix:forall raw suffix,Related raw(prefix++suffix)->
 exists first rest,raw=first++rest/\List.length first=List.length prefix/\Related first prefix/\Related rest suffix.
Proof.
 induction prefix as[|head prefix IH];intros raw suffix Relation.
 - exists[],raw;split;[reflexivity|split;[reflexivity|split;[constructor|exact Relation]]].
 - destruct raw as[|value raw];inversion Relation as[|a b xs ys Head Tail];subst.
   destruct(IH raw suffix Tail)as[first[rest[Same[Length[Prefix Suffix]]]]].
   exists(value::first),rest;split;[cbn;rewrite Same;reflexivity|split;[cbn;rewrite Length;reflexivity|split;[constructor;assumption|exact Suffix]]].
Qed.
Theorem prepare_rows raw prefix suffix:Related raw(prefix++suffix)->
 exists first rest,raw=first++rest/\List.length first=List.length prefix/\
 Related(SourcePreparation.prepare first rest)(SourcePreparation.prepare prefix suffix).
Proof.
 intro Relation;destruct(split_rows prefix raw suffix Relation)as[first[rest[Same[Length[Prefix Suffix]]]]].
 exists first,rest;split;[exact Same|split;[exact Length|apply SourcePreparationUtf8.prepare;assumption]].
Qed.
End SourcePreparationUtf8Prefix.
Print Assumptions SourcePreparationUtf8Prefix.prepare_rows.
