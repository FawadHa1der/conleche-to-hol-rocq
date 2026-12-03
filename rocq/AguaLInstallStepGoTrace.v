(** Source-only successor, outside the frozen 5549 physical-readback cohort.
    Retain the actual entry, reset, loads, pin scan and branch kind together
    with the record vector from that same selected invocation. This does not
    assert that graph decoders are unchanged across the calls. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words.
From ConLeche Require Import X64CompilerBin.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLStage.
From ConLeche Require Import AguaLAbiLayout.
From ConLeche Require Import AguaLAbiInitialHeap.
From ConLeche Require Import AguaLErecAllocMeaning.
From ConLeche Require Import AguaLErecInitializedPool.
From ConLeche Require Import AguaLInstallStepGoCode.
From ConLeche Require Import AguaLInstallSelectedCall.
From ConLeche Require Import AguaLInstallBranchTrace.
From ConLeche Require Import AguaLInstallPinFrame.
From ConLeche Require Import AguaLConcreteInstallValueRecords.
From ConLeche Require Import AguaCheckerInstallStepGoEntry.
From ConLeche Require Import AguaCheckerInstallEntryArrayFrame.
From ConLeche Require Import AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLAbiLayout AguaLAbiInitialHeap
 AguaLErecAllocMeaning AguaLErecInitializedPool AguaLInstallStepGoCode AguaLInstallSelectedCall
 AguaLInstallBranchTrace AguaLConcreteInstallValueRecords.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInstallStepGoTrace.
Local Opaque AguaCheckerSourceProgram exec invoke U W add mul.
Definition TracedReturn fuel index view s values final:=
 exists k resetValues reset tag rawName signal last start ciKind vgKind defer,
 let entry:=setLoc(setLoc(setLocs reset[6%nat]resetValues)2 tag)3(evalBin BAnd rawName(W 4294967295))in
 fuel=Datatypes.S k/\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"iw_reset"[]
  (State(heap s)(localsInit[index;view]))=Ok(resetValues,reset)/\
 ld64(heap reset)(tier0 67)(add(W 1)(mul(W 8)index))=Ok tag/\
 ld64(heap reset)(tier0 67)(add(W 2)(mul(W 8)index))=Ok rawName/\
 words(heap reset)(tier0 67)=words(heap s)(tier0 67)/\
 words(heap reset)(tier0 128)=words(heap s)(tier0 128)/\
 Branch AguaCheckerSourceProgram k "pin_in" entry start ciKind vgKind defer/\
 heap start=heap reset/\
 locals start 0%nat=index/\locals start 1%nat=view/\
 SelectedCall AguaCheckerSourceProgram k "check_decl" "install_value"
  ciKind vgKind defer start signal last/\
 values=retVal signal/\final=State(heap last)(locals s)/\
 (defer=true->exists newView groupBase,
  values=[newView;W 1;groupBase]/\
  Records(heap start)(heap final)index ciKind vgKind newView groupBase).

Lemma selected_records fuel index view start ciKind vgKind defer signal final:
 PoolSmall(heap start)->locals start 0%nat=index->locals start 1%nat=view->
 SelectedCall AguaCheckerSourceProgram fuel "check_decl" "install_value"
  ciKind vgKind defer start signal final->
 defer=true->exists newView groupBase,
 retVal signal=[newView;W 1;groupBase]/\
 Records(heap start)(heap final)index ciKind vgKind newView groupBase.
Proof.
 intros Small Index View Selected Deferred;subst defer.
 destruct Selected as[returned[called[Call[Signal Final]]]].
 rewrite Index,View in Call.
 destruct(AguaLConcreteInstallValueRecords.pool fuel index view ciKind vgKind start returned called Small Call)
  as[newView[groupBase[Returned Fields]]].
 exists newView,groupBase;split.
 - rewrite Signal,Returned;reflexivity.
 - rewrite Final;exact Fields.
Qed.

Theorem pool fuel index view s values final:
 PoolSmall(heap s)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"install_step_go"
  [index;view]s=Ok(values,final)->TracedReturn fuel index view s values final.
Proof.
 intros Small Run.
 destruct(checker_install_step_go_entry fuel index view s values final Run)
  as(k & resetValues & reset & tag & rawName & signal & last & Fuel & Reset & Tag & Name & Dispatch & Values & Final).
 pose proof(call_pool AguaCheckerSourceProgram k "iw_reset"[]
  (State(heap s)(localsInit[index;view]))resetValues reset Reset Small)as ResetSmall.
 pose proof(@invoke_locals AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"iw_reset"[]
  (State(heap s)(localsInit[index;view]))resetValues reset Reset)as ResetLocals.
 destruct(checker_install_entry_arrays "iw_reset" k[](State(heap s)(localsInit[index;view]))resetValues reset
  ltac:(right;right;right;left;reflexivity)Reset)as[Rows Pins].
 set(entry:=setLoc(setLoc(setLocs reset[6%nat]resetValues)2 tag)3(evalBin BAnd rawName(W 4294967295))).
 assert(EntrySmall:PoolSmall(heap entry))by exact ResetSmall.
 assert(EntryIndex:locals entry 0%nat=index).
 { unfold entry;cbn[setLoc setLocs locals hd tl Nat.eqb];rewrite ResetLocals;reflexivity. }
 assert(EntryView:locals entry 1%nat=view).
 { unfold entry;cbn[setLoc setLocs locals hd tl Nat.eqb];rewrite ResetLocals;reflexivity. }
 destruct(AguaLInstallBranchTrace.execution AguaCheckerSourceProgram k "pin_in" "check_decl" "install_value"
  entry signal last Dispatch)as(start & ciKind & vgKind & defer & BranchRun & Selected).
 destruct(branch_arguments AguaCheckerSourceProgram k "pin_in" entry start ciKind vgKind defer BranchRun)
  as[StartIndex StartView].
 rewrite EntryIndex in StartIndex;rewrite EntryView in StartView.
 pose proof(branch_pool AguaCheckerSourceProgram k "pin_in" entry start ciKind vgKind defer BranchRun EntrySmall)
  as StartSmall.
 assert(StartHeap:heap start=heap reset).
 { exact(AguaLInstallPinFrame.branch_heap k entry start ciKind vgKind defer BranchRun). }
 assert(RecordReturn:defer=true->exists newView groupBase,
  values=[newView;W 1;groupBase]/\Records(heap start)(heap final)index ciKind vgKind newView groupBase).
 { intro Deferred.
   destruct(selected_records k index view start ciKind vgKind defer signal last
    StartSmall StartIndex StartView Selected Deferred)as[newView[groupBase[Return Fields]]].
   exists newView,groupBase;split;[rewrite Values;exact Return|rewrite Final;exact Fields]. }
 exists k,resetValues,reset,tag,rawName,signal,last,start,ciKind,vgKind,defer.
 exact(conj Fuel(conj Reset(conj Tag(conj Name(conj Rows(conj Pins(conj BranchRun
  (conj StartHeap(conj StartIndex(conj StartView(conj Selected(conj Values(conj Final RecordReturn))))))))))))).
Qed.

Theorem loaded initFuel initName initArgs table input pins mode modeValue initialLocals initValues
 fuel index view s values final:
 abiTabOk table=true->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram initFuel)initName initArgs
  (State(setGlobal(initialHeap table input pins)mode modeValue)initialLocals)=Ok(initValues,s)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"install_step_go"
  [index;view]s=Ok(values,final)->TracedReturn fuel index view s values final.
Proof.
 intros Checked Initialized Run;apply(pool fuel index view s values final);[|exact Run].
 exact(loaded_call_pool table input pins mode modeValue AguaCheckerSourceProgram initFuel initName initArgs
  initialLocals initValues s Checked Initialized).
Qed.
End AguaLInstallStepGoTrace.
Print Assumptions AguaLInstallStepGoTrace.loaded.
