(** Source-only integrated consumer. A deferred result of the actual loaded
    install_step_go retains its reset/tag/pin branch and exposes the nested
    CI call with a decoded constant value in that call's actual output heap.
    This is an intermediate CI meaning: the later allocating header/guard
    calls and final stored declaration meaning remain separate obligations. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax.
From ConLeche Require Import X64Words.
From ConLeche Require Import X64CompilerBin.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLAbiLayout.
From ConLeche Require Import AguaLAbiInitialHeap.
From ConLeche Require Import AguaLArenaNameLevelState.
From ConLeche Require Import AguaLArenaUniverseListPhysical.
From ConLeche Require Import AguaLArenaExprObservation.
From ConLeche Require Import AguaLFrontDeclRowMeaning.
From ConLeche Require Import AguaLFrontDeclRichAssembly.
From ConLeche Require Import AguaLErecAllocMeaning.
From ConLeche Require Import AguaLErecInitializedPool.
From ConLeche Require Import AguaLIwReset.
From ConLeche Require Import AguaLIwResetMeaning.
From ConLeche Require Import AguaLInstallBranchTrace.
From ConLeche Require Import AguaLInstallSelectedCall.
From ConLeche Require Import AguaLInstallStepGoTrace.
From ConLeche Require Import AguaLInstallResetTrace.
From ConLeche Require Import AguaLInstallValueEntry.
From ConLeche Require Import AguaLErecCiDenotation.
From ConLeche Require Import AguaCheckerSourceProgram.
From ConLeche Require Import AguaCheckerInstallValueOwned.
From ConLeche Require Import AguaCheckerErecCi.
From ConLeche Require Import AguaCheckerErecAlloc.
From ConLeche Require Import AguaCheckerDlpCopy.
Import ListNotations X64Words X64CompilerBin AguaL AguaLAbiLayout AguaLAbiInitialHeap
 AguaLArenaNameLevelState AguaLArenaUniverseListPhysical AguaLArenaExprObservation
 AguaLFrontDeclRowMeaning AguaLFrontDeclRichAssembly AguaLErecAllocMeaning AguaLErecInitializedPool
 AguaLIwReset AguaLInstallBranchTrace AguaLInstallSelectedCall AguaLInstallStepGoTrace
 AguaLInstallResetTrace AguaLErecCiDenotation.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInstallCiDenotation.
Local Opaque AguaCheckerSourceProgram exec invoke U W add mul.
Definition DeferredCiMeaning levels fuel index view s final cv:=
 exists k reset tag rawName selected ciKind vgKind ivValues ivFinal ciFuel ciValues ciFinal pointer,
 let branchEntry:=setLoc(setLoc(setLocs reset[6%nat][])2 tag)3(evalBin BAnd rawName(W 4294967295))in
 fuel=Datatypes.S k/\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"iw_reset"[]
  (State(heap s)(localsInit[index;view]))=Ok([],reset)/\
 reset=State(iwResetMemory(heap s))(localsInit[index;view])/\
 ld64(heap reset)(tier0 67)(add(W 1)(mul(W 8)index))=Ok tag/\
 ld64(heap reset)(tier0 67)(add(W 2)(mul(W 8)index))=Ok rawName/\
 Branch AguaCheckerSourceProgram k "pin_in" branchEntry selected ciKind vgKind true/\
 heap selected=iwResetMemory(heap s)/\locals selected 0%nat=index/\locals selected 1%nat=view/\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"install_value"
  [index;view;ciKind;vgKind]selected=Ok(ivValues,ivFinal)/\
 k=Datatypes.S ciFuel/\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram ciFuel)"erec_ci"[index;ciKind]
  (AguaLInstallValueEntry.entry selected index view ciKind vgKind)=Ok(ciValues,ciFinal)/\
 ciValues=[pointer]/\ConstantRecordMeaning levels(heap ciFinal)pointer cv/\
 final=State(heap ivFinal)(locals s).
Theorem retained names levels lists graph fuel index view s values final cv newView groupBase:
 PoolSmall(heap s)->NameLevelState names levels(heap s)->
 UniverseListsObserved lists(heap s)->ExprObserved graph(heap s)->
 ConstantWordsMeaning levels(heap s)(declarationRow(heap s)index)cv->
 GraphTracedReturn names levels lists graph fuel index view s values final->
 values=[newView;W 1;groupBase]->DeferredCiMeaning levels fuel index view s final cv.
Proof.
 intros Small Names Lists Expressions Constant Trace Returned.
 destruct Trace as(k & reset & tag & rawName & signal & last & selected & ciKind & vgKind & defer &
  Fuel & Reset & ResetState & Tag & Name & BranchRun & SelectedHeap & SelectedNames & SelectedLists &
  SelectedExpressions & NameReads & Index & View & Selected & Values & Final & Records).
 destruct defer;unfold SelectedCall in Selected;destruct Selected as[ivValues[ivFinal[Call[Signal Last]]]].
 - rewrite Index,View in Call.
   assert(SelectedConstant:ConstantWordsMeaning levels(heap selected)(declarationRow(heap selected)index)cv).
   { rewrite SelectedHeap,AguaLIwResetMeaning.row.
     apply(AguaLIwResetMeaning.constant names levels lists graph(heap s));try assumption.
     exact(state_names _ _ _ Names). }
   assert(SelectedSmall:PoolSmall(heap selected)).
   { pose proof(call_pool AguaCheckerSourceProgram k "iw_reset"[]
      (State(heap s)(localsInit[index;view]))[]reset Reset Small)as ResetSmall.
     rewrite SelectedHeap;rewrite ResetState in ResetSmall;exact ResetSmall. }
   destruct(AguaLInstallValueEntry.execution AguaCheckerSourceProgram k "install_value"
    "erec_ci" "install_header" "install_value_guards" "env_push" "erec_vg"
    index view ciKind vgKind selected ivValues ivFinal checker_install_value_lookup Call)
   as(ciFuel & ciValues & ciFinal & headerValues & second & guarded & pushValues & fourth &
    groupValues & fifth & CiFuel & CiCall & Header & Guard & Push & Group & IvValues & IvFinal).
   destruct(AguaLErecCiDenotation.invocation names levels lists graph AguaCheckerSourceProgram ciFuel
    "erec_ci" "erec_alloc" "dlp_copy" index ciKind
    (AguaLInstallValueEntry.entry selected index view ciKind vgKind)ciValues ciFinal cv
    SelectedSmall(state_names _ _ _ SelectedNames)SelectedLists SelectedExpressions SelectedConstant
    checker_erec_ci_lookup checker_erec_alloc_lookup checker_dlp_copy_lookup CiCall)
   as(pointer & CiValues & Meaning & Kind & Top).
   exists k,reset,tag,rawName,selected,ciKind,vgKind,ivValues,ivFinal,ciFuel,ciValues,ciFinal,pointer.
   split;[exact Fuel|split;[exact Reset|split;[exact ResetState|split;[exact Tag|split;[exact Name|]]]]].
   split;[exact BranchRun|split;[exact SelectedHeap|split;[exact Index|split;[exact View|split;[exact Call|]]]]].
   split;[exact CiFuel|split;[exact CiCall|split;[exact CiValues|split;[exact Meaning|]]]].
   rewrite Final,Last;reflexivity.
 - pose proof(f_equal(fun result=>nth 1 result(W 0))Returned)as Flag.
   rewrite Values,Signal in Flag;cbn[retVal nth]in Flag;discriminate.
Qed.
Theorem loaded names levels lists graph initFuel initName initArgs table input pins mode modeValue
 initialLocals initValues fuel index view s values final declaration newView groupBase:
 abiTabOk table=true->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram initFuel)initName initArgs
  (State(setGlobal(initialHeap table input pins)mode modeValue)initialLocals)=Ok(initValues,s)->
 NameLevelState names levels(heap s)->UniverseListsObserved lists(heap s)->ExprObserved graph(heap s)->
 DeclarationRowMeaning levels(heap s)index declaration->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"install_step_go"
  [index;view]s=Ok(values,final)->values=[newView;W 1;groupBase]->
 exists cv value,
 ConstantWordsMeaning levels(heap s)(declarationRow(heap s)index)cv/\
 DeclarationForm cv value(nth 7(declarationRow(heap s)index)(W 0))
  [nth 0(declarationRow(heap s)index)(W 0);nth 6(declarationRow(heap s)index)(W 0)]declaration/\
 DeferredCiMeaning levels fuel index view s final cv.
Proof.
 intros Checked Initialized Names Lists Expressions[cv[value[Constant[Form Body]]]]Run Returned.
 pose proof(AguaLInstallStepGoTrace.loaded initFuel initName initArgs table input pins mode modeValue
  initialLocals initValues fuel index view s values final Checked Initialized Run)as Trace.
 pose proof(AguaLInstallResetTrace.retained names levels lists graph fuel index view s values final
  Names Lists Expressions Trace)as GraphTrace.
 pose proof(loaded_call_pool table input pins mode modeValue AguaCheckerSourceProgram initFuel initName initArgs
  initialLocals initValues s Checked Initialized)as Small.
 exists cv,value;split;[exact Constant|split;[exact Form|]].
 exact(retained names levels lists graph fuel index view s values final cv newView groupBase
  Small Names Lists Expressions Constant GraphTrace Returned).
Qed.
End AguaLInstallCiDenotation.
Print Assumptions AguaLInstallCiDenotation.loaded.
