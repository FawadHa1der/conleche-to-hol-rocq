(** The actual line_rec constant payload supplies exactly the list pointer
    consumed by ls_put. The returned pool slice represents those parsed IDs. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Frontend X64Words AguaL AguaLArenaPool AguaLArenaPoolReadback AguaLArenaMemoLayout
 AguaLFrontInputList AguaLFrontSourceBool AguaLFrontSourceNatListWords AguaLFrontSourceConstantPayload
 AguaLFrontSourceIds AguaLFrontUniversePutModel AguaLFrontUniversePutReadback
 AguaLFrontUniverseReadModel AguaLFrontUniverseReadIds AguaLFrontUniverseSourceList
 ScanCursor ScanCursorNatList ScanCursorResult.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLArenaPoolReadback AguaLArenaMemoLayout
 AguaLFrontInputList AguaLFrontSourceBool AguaLFrontSourceNatListWords AguaLFrontSourceConstantPayload
 AguaLFrontSourceIds AguaLFrontUniversePutModel AguaLFrontUniversePutReadback
 AguaLFrontUniverseReadModel AguaLFrontUniverseReadIds AguaLFrontUniverseSourceList ScanCursorResult.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontUniversePointer.
Theorem universe_pointer_ids fuel m start ids entries:
 Z.of_nat(List.length(bytes m 243))<wordModulus->ListPointer m start ids->
 universeReadFuel fuel m(add start(W 1))=Some entries->map universeEntryId entries=ids.
Proof.
 intros Size[ending Parsed]Run;unfold ScanCursorNatList.scanNatList,ScanCursorNatList.scanNatListLoop in Parsed.
 destruct(Nat.eqb(ScanCursor.byteAt(frontInput m)(Z.to_nat(U start)))91);[|discriminate].
 rewrite(index_word start)in Run;rewrite natural_increment in Run.
 eapply universe_source_list;[exact Size|exact Parsed|exact Run].
Qed.
Theorem universe_put_pointer fuel m start ids values final:
 PoolOK m->Z.of_nat(List.length(bytes m 243))<wordModulus->ListPointer m start ids->
 universePutModel fuel m start=Some(values,final)->
 exists entries count,values=[poolTop m;count] /\
 universeReadFuel fuel m(add start(W 1))=Some entries /\map universeEntryId entries=ids /\
 U count=Z.of_nat(List.length ids) /\poolWords final(poolTop m)count=map snd entries.
Proof.
 intros Pool Size Pointer Run;destruct(universe_put_model_readback fuel m start values final Pool Run)
  as[entries[count[Values[Read[Length Contents]]]]].
 pose proof(universe_pointer_ids fuel m start ids entries Size Pointer Read)as Ids.
 exists entries,count;split;[exact Values|split;[exact Read|split;[exact Ids|split;[|exact Contents]]]].
 rewrite <-Ids,length_map;exact Length.
Qed.
Theorem universe_put_pointer_handles fuel m start ids values final handles:
 PoolOK m->Z.of_nat(List.length(bytes m 243))<wordModulus->ListPointer m start ids->
 FrontSourceTable 65(W 71)(MemoSchema 73(W 66))m handles->universePutModel fuel m start=Some(values,final)->
 exists count,values=[poolTop m;count] /\U count=Z.of_nat(List.length ids) /\
 table_get_list handles ids=Some(poolWords final(poolTop m)count).
Proof.
 intros Pool Size Pointer Table Run.
 destruct(universe_put_pointer fuel m start ids values final Pool Size Pointer Run)as[entries[count[Values[Read[Ids[Length Contents]]]]]].
 exists count;split;[exact Values|split;[exact Length|]].
 rewrite Contents,<-Ids;apply(universe_read_table fuel m(add start(W 1))entries handles Table Read).
Qed.
End AguaLFrontUniversePointer.
Print Assumptions AguaLFrontUniversePointer.universe_put_pointer_handles.
