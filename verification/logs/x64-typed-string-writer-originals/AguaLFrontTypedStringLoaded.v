(** The literal staged scan_string and str_put_esc calls establish the
    typed interner query.  Concrete accepted lookup/decoder/emitter proofs
    discharge every generic helper contract.  A nonzero scan result and
    successful actual writer call suffice for exact source-byte validity.
    These are source-interpreter results, not native x64 execution claims. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Scan ScanTypes X64Words AguaL AguaLArenaPool
 AguaLCoreGrowth AguaLArenaNameGraph AguaLArenaNameStores AguaLArenaNameStringSlices
 AguaLFrontInputSlice AguaLFrontInputList AguaLFrontEscapeLoopCode
 AguaLFrontTypedStringQuery AguaCheckerSourceProgram
 AguaCheckerFrontEscapeLoop AguaCheckerFrontStrPut AguaCheckerFrontScanString.
Import ListNotations X64Words AguaL AguaLArenaPool AguaLCoreGrowth
 AguaLArenaNameGraph AguaLArenaNameStores AguaLArenaNameStringSlices
 AguaLFrontInputSlice AguaLFrontInputList AguaLFrontEscapeLoopCode AguaLFrontTypedStringQuery.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontTypedStringLoaded.
Local Opaque word byte U W add sub AguaCheckerSourceProgram.

Theorem str_put_query fuel state start ending values final payload :
 PoolOK(heap state) ->
 Scan.unescape(frontRemaining(heap state)ending start)=Some payload ->
 Scan.validUTF8 payload=true ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_put_esc"
  [start;ending]state=Ok(values,final) ->
 locals final=locals state /\ exists count,values=[poolTop(heap state);count] /\
 TypedStringWrite(heap state)(heap final)count payload.
Proof.
 apply(str_put_typed_query AguaCheckerSourceProgram fuel "str_put_esc" "esc_one" "utf8_put"
  state start ending values final payload);
 [exact checker_str_put_esc_lookup|exact checker_escape_read_contract|exact checker_escape_write_contract].
Qed.

Theorem string_token_query scanFuel putFuel state index cursor checked values final :
 PoolOK(heap state) -> Z.of_nat(List.length(bytes(heap state)243))+4<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram scanFuel)"scan_string"
  [index]state=Ok([cursor],checked) -> cursor<>W 0 ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram putFuel)"str_put_esc"
  [add index(W 1);sub cursor(W 1)]checked=Ok(values,final) ->
 checked=state /\ locals final=locals state /\ exists count payload,
 values=[poolTop(heap state);count] /\
 Scan.naiveStr(skipn(Z.to_nat(U index))(frontInput(heap state)))=
  ScanTypes.ok payload(skipn(Z.to_nat(U cursor))(frontInput(heap state))) /\
 Scan.validUTF8 payload=true /\ TypedStringWrite(heap state)(heap final)count payload.
Proof.
 intros Pool Size ScanRun Nonzero PutRun.
 destruct(checker_scan_string_source scanFuel state index[cursor]checked Size ScanRun)as[Cursor Same].
 injection Cursor as Cursor;subst checked;split;[reflexivity|].
 exact(string_token_typed_query AguaCheckerSourceProgram putFuel "str_put_esc" "esc_one" "utf8_put"
  state index cursor values final checker_str_put_esc_lookup checker_escape_read_contract
  checker_escape_write_contract Pool Size Cursor Nonzero PutRun).
Qed.

Theorem string_token_query_mode_names graph scanFuel putFuel state index cursor checked values final :
 PoolOK(heap state) -> CoreModeOK(heap state) ->
 NameStores graph(heap state) -> NameStringSlices(heap state) ->
 Z.of_nat(List.length(bytes(heap state)243))+4<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram scanFuel)"scan_string"
  [index]state=Ok([cursor],checked) -> cursor<>W 0 ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram putFuel)"str_put_esc"
  [add index(W 1);sub cursor(W 1)]checked=Ok(values,final) ->
 checked=state /\ locals final=locals state /\ exists count payload,
 values=[poolTop(heap state);count] /\
 Scan.naiveStr(skipn(Z.to_nat(U index))(frontInput(heap state)))=
  ScanTypes.ok payload(skipn(Z.to_nat(U cursor))(frontInput(heap state))) /\
 Scan.validUTF8 payload=true /\ TypedStringWrite(heap state)(heap final)count payload /\
 NameStores graph(heap final) /\ NameStringSlices(heap final) /\ CoreModeOK(heap final) /\
 (scratchFlag(heap final)=W 0 -> U(poolTop(heap state))<1099511627776).
Proof.
 intros Pool Mode Stores Slices Size ScanRun Nonzero PutRun.
 destruct(string_token_query scanFuel putFuel state index cursor checked values final
  Pool Size ScanRun Nonzero PutRun)as[Same[Locals[count[payload[Values[Parsed[Valid Written]]]]]]].
 destruct(typed_string_write_names graph(heap state)(heap final)count payload Written Stores Slices)
  as[AfterStores AfterSlices].
 destruct(typed_string_write_mode(heap state)(heap final)count payload Written Mode)as[AfterMode Offset].
 split;[exact Same|split;[exact Locals|exists count,payload]].
 split;[exact Values|split;[exact Parsed|split;[exact Valid|split;[exact Written|]]]].
 split;[exact AfterStores|split;[exact AfterSlices|split;assumption]].
Qed.

End AguaLFrontTypedStringLoaded.
Print Assumptions AguaLFrontTypedStringLoaded.str_put_query.
Print Assumptions AguaLFrontTypedStringLoaded.string_token_query.
Print Assumptions AguaLFrontTypedStringLoaded.string_token_query_mode_names.
