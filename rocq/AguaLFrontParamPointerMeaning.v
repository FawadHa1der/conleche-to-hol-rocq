(** Parsed declaration parameters resolve to exactly the original name-table
    list, with every resulting name read from the final physical heap. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Frontend Syntax X64Words AguaL AguaLArenaNameLevelState
 AguaLFrontDecodedIds AguaLFrontNameMeaning AguaLFrontNameTable AguaLFrontNameTableFrame AguaLFrontSourceConstantPayload
 AguaLFrontDeclMemoryFrame AguaLFrontParamPutModel AguaLFrontParamPutFrame AguaLFrontParamPutRoom AguaLFrontParamPutValues
 AguaLFrontParamPointer AguaLFrontParamReadModel AguaLFrontParamReadIds.
Import ListNotations X64Words AguaL AguaLArenaNameLevelState
 AguaLFrontDecodedIds AguaLFrontNameMeaning AguaLFrontNameTable AguaLFrontNameTableFrame AguaLFrontSourceConstantPayload
 AguaLFrontDeclMemoryFrame AguaLFrontParamPutModel AguaLFrontParamPutFrame AguaLFrontParamPutRoom AguaLFrontParamPutValues
 AguaLFrontParamPointer AguaLFrontParamReadModel AguaLFrontParamReadIds.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontParamPointerMeaning.
Theorem param_entries_decoded m handles values entries:
 DecodedIdTable(FrontNameMeaning m)handles values->Forall(ParamEntryBound handles)entries->
 exists names,table_get_list values(map paramEntryId entries)=Some names /\
 Forall2(FrontNameMeaning m)(map snd entries)names.
Proof.
 intros Decoded Bound;induction Bound as[|[id value]rest[Read Fits]Bound IH].
 - exists[];split;[reflexivity|constructor].
 - destruct(decoded_ids_get Syntax.Name(FrontNameMeaning m)handles values Decoded _ _ Read)as[name[Get Meaning]].
   destruct IH as[names[Reads Meanings]];exists(name::names);split.
   + cbn[table_get_list map];rewrite Get,Reads;reflexivity.
   + constructor;assumption.
Qed.
Theorem param_put_pointer_meaning names levels fuel m start ids values final handles nameValues:
 ParamReady m->NameLevelState names levels m->FrontNameTable m handles nameValues->
 Z.of_nat(List.length(bytes m 243))<wordModulus->ListPointer m start ids->paramPutModel fuel m start=Some(values,final)->
 NameLevelState names levels final /\FrontNameTable final handles nameValues /\
 exists base count params,values=[base;count] /\U count=Z.of_nat(List.length ids) /\
 table_get_list nameValues ids=Some params /\Forall2(FrontNameMeaning final)(paramWords final base count)params.
Proof.
 intros Ready State Table Size Pointer Model.
 pose proof(param_put_model_frame fuel m start values final Model)as Frame.
 pose proof(decl_shared_state names levels m final(param_decl_frame _ _ Frame)State)as State'.
 assert(Table':FrontNameTable final handles nameValues).
 { eapply front_name_table_frame;[exact(state_names _ _ _ State)|exact(state_names _ _ _ State')|intros h value Read;exact Read| |exact Table].
   apply decl_table_frame;try exact(param_decl_frame _ _ Frame);unfold DeclStorageArray;simpl;intuition discriminate. }
 destruct(param_put_pointer fuel m start ids values final Ready Size Pointer Model)as[entries[base[count[Values[Base[Read[Ids[Length Contents]]]]]]]].
 assert(Read':paramReadFuel fuel final(add start(W 1))=Some entries)by(rewrite(param_read_fuel_frame fuel m final _ Frame);exact Read).
 destruct(param_entries_decoded final handles nameValues entries(proj2 Table')
 (param_read_ids fuel final(add start(W 1))entries handles(proj1 Table')Read'))as[params[Get Meaning]].
 split;[exact State'|split;[exact Table'|exists base,count,params;split;[exact Values|split;[exact Length|split]]]].
 - rewrite <-Ids;exact Get.
 - rewrite Contents;exact Meaning.
Qed.
End AguaLFrontParamPointerMeaning.
Print Assumptions AguaLFrontParamPointerMeaning.param_put_pointer_meaning.
