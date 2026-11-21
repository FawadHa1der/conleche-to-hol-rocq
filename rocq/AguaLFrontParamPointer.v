(** The actual parameter loader's returned array slice represents precisely
    the IDs at the parsed list pointer, in their original order. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Frontend X64Words AguaL AguaLArenaMemoLayout
 AguaLFrontInputList AguaLFrontSourceBool AguaLFrontSourceNatListWords AguaLFrontSourceConstantPayload AguaLFrontSourceIds
 AguaLFrontParamPutModel AguaLFrontParamPutRoom AguaLFrontParamPutValues AguaLFrontParamPutReadback
 AguaLFrontParamReadModel AguaLFrontParamReadIds AguaLFrontParamSourceList ScanCursor ScanCursorNatList ScanCursorResult.
Import ListNotations X64Words AguaL AguaLArenaMemoLayout
 AguaLFrontInputList AguaLFrontSourceBool AguaLFrontSourceNatListWords AguaLFrontSourceConstantPayload AguaLFrontSourceIds
 AguaLFrontParamPutModel AguaLFrontParamPutRoom AguaLFrontParamPutValues AguaLFrontParamPutReadback
 AguaLFrontParamReadModel AguaLFrontParamReadIds AguaLFrontParamSourceList ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontParamPointer.
Theorem param_pointer_ids fuel m start ids entries:
 Z.of_nat(List.length(bytes m 243))<wordModulus->ListPointer m start ids->
 paramReadFuel fuel m(add start(W 1))=Some entries->map paramEntryId entries=ids.
Proof.
 intros Size[ending Parsed]Run;unfold ScanCursorNatList.scanNatList,ScanCursorNatList.scanNatListLoop in Parsed.
 destruct(Nat.eqb(ScanCursor.byteAt(frontInput m)(Z.to_nat(U start)))91);[|discriminate].
 rewrite(index_word start)in Run;rewrite natural_increment in Run.
 eapply param_source_list;[exact Size|exact Parsed|exact Run].
Qed.
Theorem param_put_pointer fuel m start ids values final:
 ParamReady m->Z.of_nat(List.length(bytes m 243))<wordModulus->ListPointer m start ids->
 paramPutModel fuel m start=Some(values,final)->
 exists entries base count,values=[base;count] /\ld64 m(tier0 68)(W 0)=Ok base /\
 paramReadFuel fuel m(add start(W 1))=Some entries /\map paramEntryId entries=ids /\
 U count=Z.of_nat(List.length ids) /\paramWords final base count=map snd entries.
Proof.
 intros Ready Size Pointer Run;destruct(param_put_model_readback fuel m start values final Ready Run)
 as[entries[base[count[Values[Base[Read[Length Contents]]]]]]].
 pose proof(param_pointer_ids fuel m start ids entries Size Pointer Read)as Ids.
 exists entries,base,count;split;[exact Values|split;[exact Base|split;[exact Read|split;[exact Ids|split;[|exact Contents]]]]].
 rewrite <-Ids,length_map;exact Length.
Qed.
Theorem param_put_pointer_handles fuel m start ids values final handles:
 ParamReady m->Z.of_nat(List.length(bytes m 243))<wordModulus->ListPointer m start ids->
 FrontSourceTable 64(W 70)(MemoSchema 72(W 64))m handles->paramPutModel fuel m start=Some(values,final)->
 exists base count,values=[base;count] /\U count=Z.of_nat(List.length ids) /\
 table_get_list handles ids=Some(paramWords final base count).
Proof.
 intros Ready Size Pointer Table Run.
 destruct(param_put_pointer fuel m start ids values final Ready Size Pointer Run)as[entries[base[count[Values[Base[Read[Ids[Length Contents]]]]]]]].
 exists base,count;split;[exact Values|split;[exact Length|]].
 rewrite Contents,<-Ids;apply(param_read_table fuel m(add start(W 1))entries handles Table Read).
Qed.
End AguaLFrontParamPointer.
Print Assumptions AguaLFrontParamPointer.param_put_pointer_handles.
