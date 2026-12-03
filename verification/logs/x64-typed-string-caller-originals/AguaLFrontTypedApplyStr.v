(** Actual apply_str composition with writer-derived typed query and full
    name-store preservation. The validated wrapper consumes actual scanner
    and caller runs: no supplied payload validity, SliceOK, parent liveness,
    interner capacity, or final-store/readback premise. Both runtime pool
    guards and the initial zero-body rejection remain in the executed code. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax Frontend Scan ScanTypes X64Words X64CompilerBin AguaL AguaLStage AguaLBceState
 AguaLArenaPool AguaLCoreGrowth AguaLArenaNameStores AguaLArenaNameStringSlices
 AguaLArenaTypedNameLevelStore AguaLArenaTypedNameProjection AguaLArenaTypedNameWF
 AguaLArenaTypedNameStringBytes AguaLArenaHandle AguaLArenaTypedState AguaLArenaTypedNameInternState
 AguaLFrontNameTable AguaLFrontNameTableFrame
 AguaLFrontAllTableFrame AguaLFrontStringIdFrame AguaLFrontApplyStrCode AguaLFrontNatIds
 AguaLFrontInputSlice AguaLFrontInputList AguaLFrontSourceScanStringReadout AguaLFrontSourceStringInterval
 AguaLFrontTypedStringQuery AguaLFrontTypedStringLoaded AguaLFrontTypedApplyNstr
 AguaCheckerSourceProgram AguaCheckerFrontScanString AguaCheckerFrontApplyStr.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLBceState AguaLArenaPool AguaLCoreGrowth
 AguaLArenaNameStores AguaLArenaNameStringSlices AguaLArenaTypedNameLevelStore
 AguaLArenaTypedNameProjection AguaLArenaTypedNameWF AguaLArenaTypedNameStringBytes
 AguaLArenaHandle AguaLArenaTypedState AguaLArenaTypedNameInternState
 AguaLFrontNameTable AguaLFrontNameTableFrame AguaLFrontAllTableFrame AguaLFrontStringIdFrame
 AguaLFrontApplyStrCode AguaLFrontNatIds AguaLFrontInputSlice AguaLFrontInputList
 AguaLFrontSourceScanStringReadout AguaLFrontSourceStringInterval AguaLFrontTypedStringQuery
 AguaLFrontTypedStringLoaded AguaLFrontTypedApplyNstr.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontTypedApplyStr.
Local Opaque word byte U W AguaCheckerSourceProgram.

Theorem apply_str_body hashes st rank payload fuel state signal final handles values :
 NWFAt hashes st rank -> NStoreNumbersFit st -> NStoreStringsValid st ->
 NameStores(nStoreGraph st)(heap state) -> NameStringSlices(heap state) ->
 PoolOK(heap state) -> CoreModeOK(heap state) -> FrontNameTable(heap state)handles values ->
 Scan.unescape(frontRemaining(heap state)(locals state 3)(locals state 2))=Some payload ->
 Scan.validUTF8 payload=true ->
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)
  (applyStrBody "str_put_esc" "apply_nstr")state=Ok(signal,final) ->
 signal=Returned[W 0] /\ exists q parent h ns,
 TypedNameEntry hashes st rank payload(heap final)(locals state 0)(locals state 1)handles values q parent h ns.
Proof.
 intros WF Fits Strings Stores Slices Pool Mode Names Decoded Valid Run.
 cbn[applyStrBody step evalC evalCmp evalE bind]in Run.
 destruct(eqb(locals state 2)(W 0))eqn:Nonzero;cbn[step evalE bind]in Run;[discriminate|].
 cbn[evalArgs evalE bind]in Run.
 destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"str_put_esc"
  [locals state 2;locals state 3]state)as[[pvalues ps]|error]eqn:Put;cbn[bind]in Run;[|discriminate].
 destruct(str_put_query fuel state(locals state 2)(locals state 3)pvalues ps payload Pool Decoded Valid Put)
  as[PLocals[count[PV Written]]].
 destruct(typed_string_write_names(nStoreGraph st)(heap state)(heap ps)count payload Written Stores Slices)
  as[AfterStores AfterSlices].
 destruct(typed_string_write_mode(heap state)(heap ps)count payload Written Mode)as[AfterMode Offset].
 assert(AfterNames:FrontNameTable(heap ps)handles values).
 { apply(front_name_table_frame(nStoreGraph st)(nStoreGraph st)(heap state)(heap ps)handles values
    Stores AfterStores(fun h node V=>V)).
   - exact(proj1(string_front_tables_frame(heap state)(heap ps)
      (typed_write_frame(heap state)(heap ps)count payload Written))).
   - exact Names. }
 subst pvalues;cbn[setLocs setLoc locals Nat.eqb hd tl step evalC evalE evalCmp evalBin bind
  applyStrTier applyStrOffset]in Run.
 match type of Run with context[if ?guard then _ else _]=>destruct guard eqn:Guard1 end;
  cbn[bind step evalC evalE evalCmp evalBin]in Run;[discriminate|].
 match type of Run with context[if ?guard then _ else _]=>destruct guard eqn:Guard2 end;
  cbn[bind step evalArgs evalE]in Run;[discriminate|].
 cbn[setLocs setLoc locals Nat.eqb hd tl]in Run;rewrite PLocals in Run.
 set(ready:=setLoc(setLoc ps 5(poolTop(heap state)))6 count)in *.
 destruct(invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"apply_nstr"
  [locals state 0;locals state 1;poolTop(heap state);count]ready)as[[avalues after]|error]eqn:Apply;
  cbn[bind]in Run;[|discriminate].
 destruct(apply_nstr hashes st rank payload fuel ready(locals state 0)(locals state 1)(poolTop(heap state))count
  avalues after handles values WF Fits Strings AfterStores AfterSlices
  (typed_write_query(heap state)(heap ps)count payload Written)
  (typed_write_pool(heap state)(heap ps)count payload Written)AfterMode AfterNames Apply)
  as[AV[ALocals Post]].
 cbn[step evalArgs evalE bind]in Run;injection Run as Signal Output;subst signal final.
 split;[reflexivity|exact Post].
Qed.

Theorem apply_str hashes st rank payload fuel state i pre start ending returned final handles values :
 NWFAt hashes st rank -> NStoreNumbersFit st -> NStoreStringsValid st ->
 NameStores(nStoreGraph st)(heap state) -> NameStringSlices(heap state) ->
 PoolOK(heap state) -> CoreModeOK(heap state) -> FrontNameTable(heap state)handles values ->
 Scan.unescape(frontRemaining(heap state)ending start)=Some payload -> Scan.validUTF8 payload=true ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"apply_str"
  [i;pre;start;ending]state=Ok(returned,final) ->
 returned=[W 0] /\ locals final=locals state /\ exists q parent h ns,
 TypedNameEntry hashes st rank payload(heap final)i pre handles values q parent h ns.
Proof.
 intros WF Fits Strings Stores Slices Pool Mode Names Decoded Valid Run.
 apply invoke_body with(fd:=exactApplyStr "str_put_esc" "apply_nstr")in Run;[|exact checker_apply_str_lookup].
 destruct Run as[r[last[Body[Values Output]]]];destruct fuel as[|fuel];[discriminate|].
 change(step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)(applyStrBody "str_put_esc" "apply_nstr")
  (AguaL.State(heap state)(localsInit[i;pre;start;ending]))=Ok(r,last))in Body.
 destruct(apply_str_body hashes st rank payload fuel(AguaL.State(heap state)(localsInit[i;pre;start;ending]))
  r last handles values WF Fits Strings Stores Slices Pool Mode Names Decoded Valid Body)as[Signal Post].
 subst r final;cbn[retVal]in Values;split;[exact Values|split;[reflexivity|exact Post]].
Qed.

Theorem validated_apply_str hashes st rank scanFuel applyFuel state i pre index cursor checked returned final handles values :
 NWFAt hashes st rank -> NStoreNumbersFit st -> NStoreStringsValid st ->
 NameStores(nStoreGraph st)(heap state) -> NameStringSlices(heap state) ->
 PoolOK(heap state) -> CoreModeOK(heap state) -> FrontNameTable(heap state)handles values ->
 Z.of_nat(List.length(bytes(heap state)243))+4<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram scanFuel)"scan_string"[index]state=Ok([cursor],checked) ->
 cursor<>W 0 ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram applyFuel)"apply_str"
  [i;pre;add index(W 1);sub cursor(W 1)]checked=Ok(returned,final) ->
 checked=state /\ returned=[W 0] /\ locals final=locals state /\ exists payload q parent h ns,
 Scan.naiveStr(skipn(Z.to_nat(U index))(frontInput(heap state)))=
  ScanTypes.ok payload(skipn(Z.to_nat(U cursor))(frontInput(heap state))) /\
 Scan.validUTF8 payload=true /\
 TypedNameEntry hashes st rank payload(heap final)i pre handles values q parent h ns.
Proof.
 intros WF Fits Strings Stores Slices Pool Mode Names Size ScanRun Nonzero Run.
 destruct(checker_scan_string_source scanFuel state index[cursor]checked Size ScanRun)as[Cursor Same].
 injection Cursor as Cursor;subst checked.
 destruct(source_string_interval(heap state)index cursor Size Cursor Nonzero)as[payload[Parsed[Decoded[Valid Bounds]]]].
 destruct(apply_str hashes st rank payload applyFuel state i pre(add index(W 1))(sub cursor(W 1))returned final
  handles values WF Fits Strings Stores Slices Pool Mode Names Decoded Valid Run)as[Returned[Locals[q[parent[h[ns Entry]]]]]].
 split;[reflexivity|split;[exact Returned|split;[exact Locals|exists payload,q,parent,h,ns]]].
 split;[exact Parsed|split;assumption].
Qed.

Theorem typed_entry_source_line hashes st rank payload m i pre handles front q parent h ns :
 TypedNameEntry hashes st rank payload m i pre handles(st_names front)q parent h ns ->
 applyLine front(LRNameStr(wordId i)(wordId pre)payload)=
 inr(mkStateD((wordId i,Syntax.NStr parent payload)::st_names front)
  (st_levels front)(st_exprs front)(st_decls front)).
Proof.
 intro Entry;cbn[applyLine].
 rewrite(entry_id_fresh hashes st rank payload m i pre handles(st_names front)q parent h ns Entry),
  (entry_parent_lookup hashes st rank payload m i pre handles(st_names front)q parent h ns Entry);reflexivity.
Qed.

Theorem validated_apply_str_am hashes a rank scanFuel applyFuel state i pre index cursor checked returned final handles values :
 NWFAt hashes(eNames(arenaStore a))rank -> NStoreNumbersFit(eNames(arenaStore a)) ->
 NStoreStringsValid(eNames(arenaStore a)) -> NameStores(nStoreGraph(eNames(arenaStore a)))(heap state) ->
 NameStringSlices(heap state) -> PoolOK(heap state) -> CoreModeOK(heap state) ->
 FrontNameTable(heap state)handles values -> Z.of_nat(List.length(bytes(heap state)243))+4<wordModulus ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram scanFuel)"scan_string"[index]state=Ok([cursor],checked) ->
 cursor<>W 0 ->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram applyFuel)"apply_str"
  [i;pre;add index(W 1);sub cursor(W 1)]checked=Ok(returned,final) ->
 checked=state /\ returned=[W 0] /\ locals final=locals state /\ exists payload q parent h ns,
 Scan.naiveStr(skipn(Z.to_nat(U index))(frontInput(heap state)))=
  ScanTypes.ok payload(skipn(Z.to_nat(U cursor))(frontInput(heap state))) /\
 Scan.validUTF8 payload=true /\
 TypedNameEntry hashes(eNames(arenaStore a))rank payload(heap final)i pre handles values q parent h ns /\
 internNNode hashes(NString(@decode NameKind q)payload)a=ArenaOK(h,withArenaNames a ns).
Proof.
 intros WF Fits Strings Stores Slices Pool Mode Names Size ScanRun Nonzero Run.
 destruct(validated_apply_str hashes(eNames(arenaStore a))rank scanFuel applyFuel state i pre index cursor
  checked returned final handles values WF Fits Strings Stores Slices Pool Mode Names Size ScanRun Nonzero Run)
  as[Same[Returned[Locals[payload[q[parent[h[ns[Parsed[Valid Entry]]]]]]]]]].
 split;[exact Same|split;[exact Returned|split;[exact Locals|exists payload,q,parent,h,ns]]].
 split;[exact Parsed|split;[exact Valid|split;[exact Entry|]]].
 exact(typed_entry_am hashes a rank payload(heap final)i pre handles values q parent h ns Entry).
Qed.

End AguaLFrontTypedApplyStr.
Print Assumptions AguaLFrontTypedApplyStr.apply_str_body.
Print Assumptions AguaLFrontTypedApplyStr.apply_str.
Print Assumptions AguaLFrontTypedApplyStr.validated_apply_str.
Print Assumptions AguaLFrontTypedApplyStr.typed_entry_source_line.
Print Assumptions AguaLFrontTypedApplyStr.validated_apply_str_am.
