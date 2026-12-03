(** Source-only draft. The original literal install_step_go invocation derives
    its own dispatch state and physical read frames, then selects the exact
    source value group and concrete callee. Callee correctness is still open. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax.
From ConLeche Require Import BlockInstall.
From ConLeche Require Import SourceCheckerSplit.
From ConLeche Require Import SourceValueInstall.
From ConLeche Require Import CachedIndexedValues.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLArenaMemory.
From ConLeche Require Import AguaLArenaNameGraph.
From ConLeche Require Import AguaLArenaNameStores.
From ConLeche Require Import AguaLFrontDeclRowMeaning.
From ConLeche Require Import AguaLRomNamesPins.
From ConLeche Require Import AguaLInstallRowName.
From ConLeche Require Import AguaLInstallSelectedCall.
From ConLeche Require Import AguaLCheckerInstallDispatchEntryMeaning.
From ConLeche Require Import AguaCheckerReservedNameValues.
From ConLeche Require Import AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaNameGraph
 AguaLArenaNameStores AguaLFrontDeclRowMeaning AguaLRomNamesPins
 AguaLInstallRowName AguaLInstallSelectedCall.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W X64Words.eqb
 SourceValueInstall.guards SourceValueInstall.group.
Theorem checker_install_definition_selected graph levels index accumulator cv value hint fe fuel s values final:
 NameStores graph(heap s)->nameScratchOpen graph=false->
 DeclarationRowMeaning levels(heap s)index(DeclDefn cv value hint)->
 NamesPinned(heap s)(W 1)checkerReservedPrimaryNames->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"install_step_go"
  [index;accumulator]s=Ok(values,final)->
 exists k dispatchState pinValues signal last,
 fuel=Datatypes.S k/\locals dispatchState 0%nat=index/\
 locals dispatchState 1%nat=accumulator/\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"pin_in"
  [installName(heap dispatchState)index;W 15;W 30]dispatchState=Ok(pinValues,dispatchState)/\
 SourceValueInstall.valueStep fe(DeclDefn cv value hint)=
  (if X64Words.eqb(hd(W 0)pinValues)(W 0)then
   Some(BlockInstallation.bind(SourceValueInstall.guards fe cv value)(fun _=>
    BlockInstallation.ret(CIDefn cv value hint,
     SourceValueInstall.group SourceCheckerSplit.DefinitionValue cv value)))else None)/\
 SelectedCall AguaCheckerSourceProgram k "check_decl" "install_value"(W 1)(W 0)
  (X64Words.eqb(hd(W 0)pinValues)(W 0))(setLocs dispatchState[4%nat]pinValues)signal last/\
 values=retVal signal/\final=State(heap last)(locals s).
Proof.
 intros Stores Closed Declaration Reserved Run.
 destruct(checker_install_dispatch_entry_meaning fuel index accumulator s values final Run)
 as(k & dispatchState & signal & last & Fuel & Dispatch & Values & Final & Rows & Pins & Index & Accumulator & Tag & Name).
 assert(Reads:forall position,readWord(heap dispatchState)(tier0 128)position=readWord(heap s)(tier0 128)position).
 { intro position;unfold readWord;rewrite Pins;reflexivity. }
 destruct(definition_executed(heap s)graph levels index cv value hint fe k dispatchState signal last
  Stores Closed Rows Declaration Reserved Reads Tag Name Dispatch)as[pinValues[Pin[Source Call]]].
 exists k,dispatchState,pinValues,signal,last;repeat split;assumption.
Qed.
Theorem checker_install_theorem_selected levels index accumulator cv value fe fuel s values final:
 DeclarationRowMeaning levels(heap s)index(DeclThm cv value)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"install_step_go"
  [index;accumulator]s=Ok(values,final)->
 exists k dispatchState signal last,
 fuel=Datatypes.S k/\locals dispatchState 0%nat=index/\locals dispatchState 1%nat=accumulator/\
 SourceValueInstall.valueStep fe(DeclThm cv value)=
  Some(BlockInstallation.bind(CachedIndexedValues.header fe cv)(fun _=>
   BlockInstallation.ret(CIThm cv,SourceValueInstall.group SourceCheckerSplit.TheoremValue cv value)))/\
 SelectedCall AguaCheckerSourceProgram k "check_decl" "install_value"(W 2)(W 1)true dispatchState signal last/\
 values=retVal signal/\final=State(heap last)(locals s).
Proof.
 intros Declaration Run.
 destruct(checker_install_dispatch_entry_meaning fuel index accumulator s values final Run)
 as(k & dispatchState & signal & last & Fuel & Dispatch & Values & Final & Rows & Pins & Index & Accumulator & Tag & Name).
 destruct(theorem_executed levels(heap s)index cv value fe k dispatchState signal last Rows Declaration Tag Dispatch)
 as[Source Call].
 exists k,dispatchState,signal,last;repeat split;assumption.
Qed.
Theorem checker_install_opaque_selected graph levels index accumulator cv value fe fuel s values final:
 NameStores graph(heap s)->nameScratchOpen graph=false->
 DeclarationRowMeaning levels(heap s)index(DeclOpaque cv value)->
 NamesPinned(heap s)(W 1)checkerReservedPrimaryNames->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"install_step_go"
  [index;accumulator]s=Ok(values,final)->
 exists k dispatchState pinValues signal last,
 fuel=Datatypes.S k/\locals dispatchState 0%nat=index/\locals dispatchState 1%nat=accumulator/\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"pin_in"
  [installName(heap dispatchState)index;W 44;W 46]dispatchState=Ok(pinValues,dispatchState)/\
 SourceValueInstall.valueStep fe(DeclOpaque cv value)=
  (if X64Words.eqb(hd(W 0)pinValues)(W 0)then
   Some(BlockInstallation.bind(SourceValueInstall.guards fe cv value)(fun _=>
    BlockInstallation.ret(CIAxiom cv,
     SourceValueInstall.group SourceCheckerSplit.OpaqueValue cv value)))else None)/\
 SelectedCall AguaCheckerSourceProgram k "check_decl" "install_value"(W 0)(W 2)
  (X64Words.eqb(hd(W 0)pinValues)(W 0))(setLocs dispatchState[4%nat]pinValues)signal last/\
 values=retVal signal/\final=State(heap last)(locals s).
Proof.
 intros Stores Closed Declaration Reserved Run.
 destruct(checker_install_dispatch_entry_meaning fuel index accumulator s values final Run)
 as(k & dispatchState & signal & last & Fuel & Dispatch & Values & Final & Rows & Pins & Index & Accumulator & Tag & Name).
 assert(Reads:forall position,readWord(heap dispatchState)(tier0 128)position=readWord(heap s)(tier0 128)position).
 { intro position;unfold readWord;rewrite Pins;reflexivity. }
 destruct(opaque_executed(heap s)graph levels index cv value fe k dispatchState signal last
  Stores Closed Rows Declaration Reserved Reads Tag Name Dispatch)as[pinValues[Pin[Source Call]]].
 exists k,dispatchState,pinValues,signal,last;repeat split;assumption.
Qed.
Print Assumptions checker_install_definition_selected.
Print Assumptions checker_install_theorem_selected.
Print Assumptions checker_install_opaque_selected.
