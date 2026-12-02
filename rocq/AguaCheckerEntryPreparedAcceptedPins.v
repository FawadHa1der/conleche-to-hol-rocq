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

From ConLeche Require Import AguaCheckerEntryPreparedPins AguaCheckerEntryAcceptedInput.
Theorem checker_entry_prepared_accepted_pins input pins mode value fuel arguments values final:
 values<>[W 1]->Z.of_nat(List.length input)+4<wordModulus->
 run AguaCheckerSourceProgram fuel "check_a" arguments(setGlobal(initialHeap checkerTable input pins)mode value)=Ok(values,final)->
 exists records k signal last prepared names levels lists graph persistent scratch handles nameHandles levelHandles raw user declarations,
 AllFileInputLines(frontInput(initialHeap checkerTable input pins))0 records/\
 fuel=Datatypes.S k/\values=retVal signal/\final=heap last/\applyAllFileLines StateD_init records=inr user/\
 Related declarations(SourcePreparation.prepare(st_decls SourcePreludeParse.state)(st_decls user))/\
 TenSourceState names levels lists graph persistent scratch(heap prepared)handles nameHandles levelHandles raw/\
 ParamReady(heap prepared)/\FullDeclarationArena levels(heap prepared)declarations/\
 readWord(heap prepared)(tier0 1)(W 1)=W 0/\
 NamesPinned(heap prepared)(W 1)checkerReservedPrimaryNames/\
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)checkerAfterPreparation(setLocs prepared[2%nat][W 0])=Ok(signal,last).
Proof.
 intros Accepted Size Run.
 destruct(checker_entry_accepted_input input pins mode value fuel arguments values final Accepted Size Run)as[records Parsed].
 destruct(checker_entry_prepared_pins input pins mode value records fuel arguments values final Accepted Size Parsed Run)
 as(k & signal & last & prepared & names & levels & lists & graph & persistent & scratch & handles & nameHandles & levelHandles & raw & user & declarations & Post).
 exists records,k,signal,last,prepared,names,levels,lists,graph,persistent,scratch,handles,nameHandles,levelHandles,raw,user,declarations.
 exact(conj Parsed Post).
Qed.
Print Assumptions checker_entry_prepared_accepted_pins.
