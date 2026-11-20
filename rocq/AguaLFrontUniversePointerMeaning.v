(** The exact parsed list at the actual constant pointer is decoded from the
    returned physical pool slice in the final heap, using finite concrete
    name/level readers rather than an external list decoder. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Frontend X64Words AguaL AguaLArenaPool AguaLArenaPoolReadback AguaLArenaNamePoolBounded
 AguaLArenaNameLevelState AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax AguaLArenaUniverseListSyntax
 AguaLFrontLevelTable AguaLFrontSourceConstantPayload AguaLFrontUniversePutModel AguaLFrontUniversePutFrame
 AguaLFrontUniversePutState AguaLFrontUniversePointer AguaLFrontUniverseReadModel AguaLFrontUniverseReadMeaning.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaPoolReadback AguaLArenaNamePoolBounded
 AguaLArenaNameLevelState AguaLArenaNameMemorySyntax AguaLArenaLevelSyntax AguaLArenaUniverseListSyntax
 AguaLFrontLevelTable AguaLFrontSourceConstantPayload AguaLFrontUniversePutModel AguaLFrontUniversePutFrame
 AguaLFrontUniversePutState AguaLFrontUniversePointer AguaLFrontUniverseReadModel AguaLFrontUniverseReadMeaning.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUniversePointerMeaning.
Theorem universe_put_pointer_meaning names levels fuel m start ids values final handles levelValues:
 PoolOK m->NamePoolBounded m->NameLevelState names levels m->FrontLevelTable levels m handles levelValues->
 Z.of_nat(List.length(bytes m 243))<wordModulus->ListPointer m start ids->universePutModel fuel m start=Some(values,final)->
 NameLevelState names levels final /\NamePoolBounded final /\FrontLevelTable levels final handles levelValues /\
 exists count us nf lf,values=[poolTop m;count] /\U count=Z.of_nat(List.length ids) /\
 table_get_list levelValues ids=Some us /\
 readUniverseHandles(denoteSyntaxLevel(denoteMemorySyntaxName final nf)levels lf)(poolWords final(poolTop m)count)=Some us.
Proof.
 intros Pool Bounds State Table Size Pointer Model.
 destruct(universe_put_model_state names levels m final fuel start values handles levelValues Pool Bounds State Table Model)
  as[State'[Bounds' Table']].
 destruct(universe_put_pointer fuel m start ids values final Pool Size Pointer Model)as[entries[count[Values[Read[Ids[Length Contents]]]]]].
 pose proof(universe_put_model_frame fuel m start values final Model)as Frame.
 assert(Read':universeReadFuel fuel final(add start(W 1))=Some entries)by(rewrite(universe_read_fuel_frame fuel m final _ Frame);exact Read).
 destruct(universe_read_meaning names levels final handles levelValues fuel(add start(W 1))entries
  (state_names _ _ _ State')Table' Read')as[us[nf[lf[Get Meaning]]]].
 split;[exact State'|split;[exact Bounds'|split;[exact Table'|]]].
 exists count,us,nf,lf;split;[exact Values|split;[exact Length|split]].
 - rewrite <-Ids;exact Get.
 - rewrite Contents;exact Meaning.
Qed.
End AguaLFrontUniversePointerMeaning.
Print Assumptions AguaLFrontUniversePointerMeaning.universe_put_pointer_meaning.
