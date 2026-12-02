From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax Frontend SourcePreludeParse SourcePreparation SourceHoistDecodedIndex
 SourcePreparationUtf8 SourcePreparationUtf8Prefix X64Words AguaL AguaLAbiInitialHeap AguaLArenaMemory
 AguaLFrontTenSourceState AguaLFrontUtf8State AguaLFrontPreludePrefix AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena
 AguaLFrontInputList AguaLFrontAllFileInput AguaLFrontAllFileRecord
 AguaCheckerSourceProgram AguaCheckerTable AguaCheckerEntryFrontendPrepareResources
 AguaCheckerEntryAfterFrontend AguaCheckerPrepareCompletePins
 AguaLRomNamesPins AguaCheckerReservedNameValues.
Import ListNotations X64Words AguaL AguaLAbiInitialHeap AguaLArenaMemory AguaLFrontTenSourceState
 AguaLFrontUtf8State AguaLFrontPreludePrefix AguaLFrontParamPutRoom AguaLFrontFullDeclarationArena
 AguaLFrontInputList AguaLFrontAllFileInput AguaLFrontAllFileRecord SourceHoistDecodedIndex AguaLRomNamesPins.
Open Scope string_scope.
Open Scope list_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke run checkerTable checkerAfterPreparation SourcePreludeParse.state U W.
Theorem checker_entry_prepared_pins input pins mode value records fuel arguments values final:
 values<>[W 1]->Z.of_nat(List.length input)+4<wordModulus->
 AllFileInputLines(frontInput(initialHeap checkerTable input pins))0 records->
 run AguaCheckerSourceProgram fuel "check_a" arguments(setGlobal(initialHeap checkerTable input pins)mode value)=Ok(values,final)->
 exists k signal last prepared names levels lists graph persistent scratch handles nameHandles levelHandles raw user declarations,
 fuel=Datatypes.S k/\values=retVal signal/\final=heap last/\applyAllFileLines StateD_init records=inr user/\
 Related declarations(SourcePreparation.prepare(st_decls SourcePreludeParse.state)(st_decls user))/\
 TenSourceState names levels lists graph persistent scratch(heap prepared)handles nameHandles levelHandles raw/\
 ParamReady(heap prepared)/\FullDeclarationArena levels(heap prepared)declarations/\
 readWord(heap prepared)(tier0 1)(W 1)=W 0/\
 NamesPinned(heap prepared)(W 1)checkerReservedPrimaryNames/\
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)checkerAfterPreparation(setLocs prepared[2%nat][W 0])=Ok(signal,last).
Proof.
 intros Accepted Size Parsed Run.
 destruct(checker_entry_frontend_prepare_resources input pins mode value records fuel arguments values final Size Parsed Run)
 as(k & signal & last & front & names & levels & lists & graph & persistent & scratch & handles & nameHandles & levelHandles & raw & user & Fuel & Values & Final & Fold & Utf8 & SourceState & Params & Arena & Flag & Marker & NameMemo & SeenMemo & Seen & Pins & Rest).
 assert(SignalAccepted:retVal signal<>[W 1])by(rewrite <-Values;exact Accepted).
 destruct(checker_after_frontend_success k(setLocs front[1%nat][W 0])signal last SignalAccepted Rest)
 as(FrontZero & preparedValues & prepared & Prepare & Tail).
 pose proof(utf8_decls _ _ Utf8)as Decoded.
 change(Related(st_decls raw)(st_decls SourcePreludeParse.state++st_decls user))in Decoded.
 destruct(SourcePreparationUtf8Prefix.split_rows(st_decls SourcePreludeParse.state)(st_decls raw)(st_decls user)Decoded)
 as[prefix[suffix[Rows[Length[Prefix Suffix]]]]].
 assert(Count:U(readWord(heap front)(tier0 1)(W 240))=Z.of_nat(List.length prefix)).
 { rewrite Marker,Length;change(U(W 11)=Z.of_nat(List.length SourcePreludeParse.declarations)).
   rewrite SourcePreludeParse.eleven_declarations,U_W;vm_compute;reflexivity. }
 destruct(checker_prepare_complete_pins names levels lists graph persistent scratch handles nameHandles levelHandles raw prefix suffix
 (fun _=>None)(fun _=>None)[]k(setLocs front[1%nat][W 0])preparedValues prepared SourceState Params
 ltac:(rewrite <-Rows;exact Arena)Flag Count NameMemo SeenMemo Seen Pins Prepare)
 as[PreparedValues[Locals[names'[Views[PreparedState[PreparedParams[PreparedArena[PreparedFlag PreparedPins]]]]]]]].
 subst preparedValues.
 exists k,signal,last,prepared,names',levels,lists,graph,persistent,scratch,handles,nameHandles,levelHandles,raw,user,(SourcePreparation.prepare prefix suffix).
 split;[exact Fuel|split;[exact Values|split;[exact Final|split;[exact Fold|split]]]].
 - apply SourcePreparationUtf8.prepare;assumption.
 - exact(conj PreparedState(conj PreparedParams(conj PreparedArena(conj PreparedFlag(conj PreparedPins Tail))))).
Qed.
Print Assumptions checker_entry_prepared_pins.
