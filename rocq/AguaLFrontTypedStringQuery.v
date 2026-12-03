(** A real string append supplies the exact typed interner input, including
    the complete SliceOK lifetime condition.  Source-span validation enters
    only as unescape plus UTF8 validity; the token theorem derives both from
    the actual source scanner cursor.  No new room, query, or hash premise.
    Helper contracts in the generic theorem are discharged by the loaded
    companion's already-proved concrete esc_one and utf8_put definitions. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import Scan ScanTypes ScanUtf8DecodeEncode StringStorage
 X64Words AguaL AguaLArenaMemory AguaLArenaPool AguaLArenaPoolPrefix
 AguaLCoreGrowth AguaLArenaNameGraph AguaLArenaNameStores AguaLArenaNameStringSlices
 AguaLFrontStringWriteFrame AguaLFrontStringNameFrame AguaLFrontStringCoreGrowth
 AguaLFrontInputSlice AguaLFrontInputList AguaLFrontEscapeLoopCode AguaLFrontEscapeTail
 AguaLFrontStrPutExecution AguaLFrontSourceStrPutOutput
 AguaLFrontSourceScanStringReadout AguaLFrontSourceStringInterval
 AguaLTypedNameStringQuery.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaPool AguaLArenaPoolPrefix
 AguaLCoreGrowth AguaLArenaNameGraph AguaLArenaNameStores AguaLArenaNameStringSlices
 AguaLFrontStringWriteFrame AguaLFrontStringNameFrame AguaLFrontStringCoreGrowth
 AguaLFrontInputSlice AguaLFrontInputList AguaLFrontEscapeLoopCode AguaLFrontEscapeTail
 AguaLFrontStrPutExecution AguaLFrontSourceStrPutOutput
 AguaLFrontSourceScanStringReadout AguaLFrontSourceStringInterval
 AguaLTypedNameStringQuery.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontTypedStringQuery.
Local Opaque word byte U W add sub.

Record TypedStringWrite m final count payload : Prop := MakeTypedStringWrite {
 typed_write_frame : StringWriteFrame m final;
 typed_write_growth : CorePoolGrew m final;
 typed_write_frontier : poolTop final=add(poolTop m)count;
 typed_write_unsigned : U(poolTop final)=U(poolTop m)+U count;
 typed_write_length : U count=Z.of_nat(List.length payload);
 typed_write_query : StringQuery final(poolTop m)count payload;
 typed_write_pool : PoolOK final
}.

Theorem typed_string_write_mode m final count payload :
 TypedStringWrite m final count payload -> CoreModeOK m ->
 CoreModeOK final /\ (scratchFlag final=W 0 -> U(poolTop m)<1099511627776).
Proof.
 intros Written Mode.
 pose proof(mode_grew m final Mode(typed_write_growth m final count payload Written))as After.
 split;[exact After|].
 apply(mode_slice_zero final(poolTop m)count After).
 exact(proj1(typed_write_query m final count payload Written)).
Qed.

Theorem typed_string_write_names graph m final count payload :
 TypedStringWrite m final count payload -> NameStores graph m -> NameStringSlices m ->
 NameStores graph final /\ NameStringSlices final.
Proof.
 intros Written Stores Slices.
 pose proof(typed_write_frame m final count payload Written)as Frame.
 pose proof(typed_write_growth m final count payload Written)as Growth.
 split.
 - apply(string_name_stores graph m final Frame(grew_below m final Growth)
    (name_string_slices_bounded m Slices));exact Stores.
 - exact(string_write_name_string_slices m final Frame Growth Slices).
Qed.

Theorem str_put_typed_query p fuel name escapeName utf8Name state start ending values final payload :
 lookup p name=Some(exactStrPutEscape escapeClasses escapeName utf8Name) ->
 EscapeReadContract p escapeName -> EscapeWriteContract p utf8Name ->
 PoolOK(heap state) ->
 Scan.unescape(frontRemaining(heap state)ending start)=Some payload ->
 Scan.validUTF8 payload=true ->
 invoke p(exec p fuel)name[start;ending]state=Ok(values,final) ->
 locals final=locals state /\ exists count,values=[poolTop(heap state);count] /\
 TypedStringWrite(heap state)(heap final)count payload.
Proof.
 intros Lookup Read Write Pool Decoded Valid Run.
 destruct(str_put_escape_invoke p fuel escapeClasses name escapeName utf8Name state start ending values final
  Lookup Read Write Run)as[Locals Model].
 destruct(str_put_core_growth p fuel escapeClasses name escapeName utf8Name state start ending values final
  Lookup Read Write Pool Run)as[count[Values[Frame[Top[Unsigned[Growth[Slice AfterPool]]]]]]].
 destruct(str_put_source_output p fuel name escapeName utf8Name state start ending values final
  Lookup Read Write Pool Run)as[other[stored[Other[DecodedOther[Length[Cells Rest]]]]]].
 rewrite Decoded in DecodedOther;injection DecodedOther as Same;subst stored.
 rewrite Values in Other;injection Other as Same;subst other.
 split;[exact Locals|exists count;split;[exact Values|]].
 constructor;try assumption.
 apply(proj2(string_query_iff(heap final)(poolTop(heap state))count payload)).
 split;[exact Slice|split;[|exact Cells]].
 apply(proj1(ScanUtf8DecodeEncode.valid_iff payload));exact Valid.
Qed.

Theorem string_token_typed_query p fuel name escapeName utf8Name state index cursor values final :
 lookup p name=Some(exactStrPutEscape escapeClasses escapeName utf8Name) ->
 EscapeReadContract p escapeName -> EscapeWriteContract p utf8Name ->
 PoolOK(heap state) -> Z.of_nat(List.length(bytes(heap state)243))+4<wordModulus ->
 cursor=sourceScanString(heap state)index -> cursor<>W 0 ->
 invoke p(exec p fuel)name[add index(W 1);sub cursor(W 1)]state=Ok(values,final) ->
 locals final=locals state /\ exists count payload,values=[poolTop(heap state);count] /\
 Scan.naiveStr(skipn(Z.to_nat(U index))(frontInput(heap state)))=
  ScanTypes.ok payload(skipn(Z.to_nat(U cursor))(frontInput(heap state))) /\
 Scan.validUTF8 payload=true /\ TypedStringWrite(heap state)(heap final)count payload.
Proof.
 intros Lookup Read Write Pool Size Cursor Nonzero Run.
 destruct(source_string_interval(heap state)index cursor Size Cursor Nonzero)
  as[payload[Parsed[Decoded[Valid Bounds]]]].
 destruct(str_put_typed_query p fuel name escapeName utf8Name state(add index(W 1))(sub cursor(W 1))
  values final payload Lookup Read Write Pool Decoded Valid Run)as[Locals[count[Values Written]]].
 split;[exact Locals|exists count,payload;split;[exact Values|split;[exact Parsed|split;assumption]]].
Qed.

End AguaLFrontTypedStringQuery.
Print Assumptions AguaLFrontTypedStringQuery.typed_string_write_mode.
Print Assumptions AguaLFrontTypedStringQuery.typed_string_write_names.
Print Assumptions AguaLFrontTypedStringQuery.str_put_typed_query.
Print Assumptions AguaLFrontTypedStringQuery.string_token_typed_query.
