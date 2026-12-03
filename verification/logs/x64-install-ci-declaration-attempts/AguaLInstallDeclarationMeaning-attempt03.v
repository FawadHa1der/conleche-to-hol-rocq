(** Decode the ordinary constant selected by an actual loaded install_step_go
    invocation. Its tag and CI kind come from the retained reset/load/pin
    trace. The conclusion concerns the intermediate erec_ci output heap;
    preserving its meaning through the later allocating guards and push is
    still required for the final installed-environment theorem. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import Syntax X64Words X64CompilerBin AguaL.
From ConLeche Require Import AguaLAbiLayout AguaLAbiInitialHeap AguaLArenaMemory
 AguaLArenaWriteRecord AguaLArenaNameLevelState AguaLArenaUniverseListPhysical
 AguaLArenaExprObservation AguaLFrontIdGet AguaLFrontDeclRowMeaning.
From ConLeche Require Import AguaLErecAllocMeaning AguaLErecInitializedPool
 AguaLIwReset AguaLIwResetMeaning AguaLInstallRowName AguaLInstallSourceSelection
 AguaLInstallBranchTrace AguaLInstallSelectedCall AguaLInstallStepGoTrace
 AguaLInstallResetTrace AguaLInstallValueEntry AguaLErecCiDeclarationMeaning.
From ConLeche Require Import AguaCheckerSourceProgram AguaCheckerInstallValueOwned
 AguaCheckerErecCi AguaCheckerErecAlloc AguaCheckerDlpCopy.
Import ListNotations X64Words X64CompilerBin AguaL AguaLAbiLayout AguaLAbiInitialHeap
 AguaLArenaMemory AguaLArenaWriteRecord AguaLArenaNameLevelState
 AguaLArenaUniverseListPhysical AguaLArenaExprObservation AguaLFrontIdGet
 AguaLFrontDeclRowMeaning AguaLErecAllocMeaning AguaLErecInitializedPool AguaLIwReset
 AguaLInstallRowName AguaLInstallSourceSelection AguaLInstallBranchTrace
 AguaLInstallSelectedCall AguaLInstallStepGoTrace AguaLInstallResetTrace
 AguaLErecCiDeclarationMeaning.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInstallDeclarationMeaning.
Local Opaque U W add mul invoke exec AguaCheckerSourceProgram.

Lemma deferred_kinds p fuel pin entry selected ciKind vgKind:
 Branch p fuel pin entry selected ciKind vgKind true->
 (locals entry 2%nat=W 2 /\ ciKind=W 1 /\ vgKind=W 0) \/
 (locals entry 2%nat=W 3 /\ ciKind=W 2 /\ vgKind=W 1) \/
 (locals entry 2%nat=W 4 /\ ciKind=W 0 /\ vgKind=W 2).
Proof.
 intro Run;inversion Run;subst.
 - left;split.
   + Show. apply X64Words.eqb_spec;assumption.
   + split;reflexivity.
 - right;left;split;[apply X64Words.eqb_spec;assumption|split;reflexivity].
 - right;right;split;[apply X64Words.eqb_spec;assumption|split;reflexivity].
Qed.

Lemma selected_constant p fuel pin entry selected ciKind vgKind declaration:
 Branch p fuel pin entry selected ciKind vgKind true->
 locals entry 2%nat=declarationTag declaration->
 exists ci,stepCI ciKind declaration=Some ci.
Proof.
 intros BranchRun Tag.
 destruct(deferred_kinds p fuel pin entry selected ciKind vgKind BranchRun)
 as[[Kind[Ci Vg]]|[[Kind[Ci Vg]]|[Kind[Ci Vg]]]];rewrite Tag in Kind;subst ciKind.
 - destruct declaration as[cv|cv value hint|cv value|cv value|basis|block parameters|quot cv];
   cbn[declarationTag]in Kind;try discriminate.
   exists(CIDefn cv value hint);unfold stepCI;rewrite X64Words.eqb_refl;reflexivity.
 - destruct declaration as[cv|cv value hint|cv value|cv value|basis|block parameters|quot cv];
   cbn[declarationTag]in Kind;try discriminate.
   exists(CIThm cv);unfold stepCI;rewrite X64Words.eqb_refl;reflexivity.
 - destruct declaration as[cv|cv value hint|cv value|cv value|basis|block parameters|quot cv];
   cbn[declarationTag]in Kind;try discriminate.
   exists(CIAxiom cv);unfold stepCI;rewrite X64Words.eqb_refl;reflexivity.
Qed.

Definition DeferredDecoded levels fuel index view s final declaration:=
 exists k reset tag rawName selected ciKind vgKind ivValues ivFinal ciFuel ciValues ciFinal pointer ci,
 let entry:=setLoc(setLoc(setLocs reset[6%nat][])2 tag)3(evalBin BAnd rawName(W 4294967295))in
 fuel=Datatypes.S k /\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"iw_reset"[]
  (State(heap s)(localsInit[index;view]))=Ok([],reset) /\
 reset=State(iwResetMemory(heap s))(localsInit[index;view]) /\
 ld64(heap reset)(tier0 67)(add(W 1)(mul(W 8)index))=Ok tag /\
 ld64(heap reset)(tier0 67)(add(W 2)(mul(W 8)index))=Ok rawName /\
 Branch AguaCheckerSourceProgram k "pin_in" entry selected ciKind vgKind true /\
 heap selected=iwResetMemory(heap s) /\ locals selected 0%nat=index /\ locals selected 1%nat=view /\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"install_value"
  [index;view;ciKind;vgKind]selected=Ok(ivValues,ivFinal) /\
 k=Datatypes.S ciFuel /\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram ciFuel)"erec_ci"[index;ciKind]
  (AguaLInstallValueEntry.entry selected index view ciKind vgKind)=Ok(ciValues,ciFinal) /\
 stepCI ciKind declaration=Some ci /\ ciValues=[pointer] /\
 OrdinaryRecordMeaning levels(heap ciFinal)pointer ci /\
 final=State(heap ivFinal)(locals s).

Theorem retained names levels lists graph fuel index view s values final declaration newView groupBase:
 PoolSmall(heap s)->NameLevelState names levels(heap s)->
 UniverseListsObserved lists(heap s)->ExprObserved graph(heap s)->
 DeclarationRowMeaning levels(heap s)index declaration->
 GraphTracedReturn names levels lists graph fuel index view s values final->
 values=[newView;W 1;groupBase]->DeferredDecoded levels fuel index view s final declaration.
Proof.
 intros Small Names Lists Expressions Declaration Trace Returned.
 destruct Trace as(k & reset & tag & rawName & signal & last & selected & ciKind & vgKind & defer &
  Fuel & Reset & ResetState & Tag & Name & BranchRun & SelectedHeap & SelectedNames & SelectedLists &
  SelectedExpressions & NameReads & Index & View & Selected & Values & Final & Records).
 destruct defer;unfold SelectedCall in Selected;destruct Selected as[ivValues[ivFinal[Call[Signal Last]]]].
 - rewrite Index,View in Call.
   assert(Rows:words(heap reset)(tier0 67)=words(heap s)(tier0 67)).
   { rewrite ResetState;cbn[heap];unfold iwResetMemory;apply words_set64_other;discriminate. }
   pose proof(physical_tag levels(heap s)(heap reset)index declaration Rows Declaration)as SourceTag.
   unfold installTagIndex in SourceTag.
   rewrite(front_id_ld64 _ _ _ _ Tag)in SourceTag.
   destruct(selected_constant AguaCheckerSourceProgram k "pin_in"
    (setLoc(setLoc(setLocs reset[6%nat][])2 tag)3(evalBin BAnd rawName(W 4294967295)))
    selected ciKind vgKind declaration BranchRun SourceTag)as[ci Selection].
   assert(SelectedDeclaration:DeclarationRowMeaning levels(heap selected)index declaration).
   { rewrite SelectedHeap;apply(AguaLIwResetMeaning.declaration_row names levels lists graph(heap s));
     try assumption;exact(state_names _ _ _ Names). }
   assert(SelectedSmall:PoolSmall(heap selected)).
   { pose proof(call_pool AguaCheckerSourceProgram k "iw_reset"[]
      (State(heap s)(localsInit[index;view]))[]reset Reset Small)as ResetSmall.
     rewrite SelectedHeap;rewrite ResetState in ResetSmall;exact ResetSmall. }
   destruct(AguaLInstallValueEntry.execution AguaCheckerSourceProgram k "install_value"
    "erec_ci" "install_header" "install_value_guards" "env_push" "erec_vg"
    index view ciKind vgKind selected ivValues ivFinal checker_install_value_lookup Call)
   as(ciFuel & ciValues & ciFinal & headerValues & second & guarded & pushValues & fourth &
    groupValues & fifth & CiFuel & CiCall & Header & Guard & Push & Group & IvValues & IvFinal).
   destruct(AguaLErecCiDeclarationMeaning.selected names levels lists graph AguaCheckerSourceProgram ciFuel
    "erec_ci" "erec_alloc" "dlp_copy" index ciKind
    (AguaLInstallValueEntry.entry selected index view ciKind vgKind)ciValues ciFinal declaration ci
    SelectedSmall(state_names _ _ _ SelectedNames)SelectedLists SelectedExpressions SelectedDeclaration
    Selection checker_erec_ci_lookup checker_erec_alloc_lookup checker_dlp_copy_lookup CiCall)
   as(pointer & CiValues & Meaning).
   exists k,reset,tag,rawName,selected,ciKind,vgKind,ivValues,ivFinal,ciFuel,ciValues,ciFinal,pointer,ci.
   split;[exact Fuel|split;[exact Reset|split;[exact ResetState|split;[exact Tag|split;[exact Name|]]]]].
   split;[exact BranchRun|split;[exact SelectedHeap|split;[exact Index|split;[exact View|split;[exact Call|]]]]].
   split;[exact CiFuel|split;[exact CiCall|split;[exact Selection|split;[exact CiValues|split;[exact Meaning|]]]]].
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
 DeferredDecoded levels fuel index view s final declaration.
Proof.
 intros Checked Initialized Names Lists Expressions Declaration Run Returned.
 pose proof(AguaLInstallStepGoTrace.loaded initFuel initName initArgs table input pins mode modeValue
  initialLocals initValues fuel index view s values final Checked Initialized Run)as Trace.
 pose proof(AguaLInstallResetTrace.retained names levels lists graph fuel index view s values final
  Names Lists Expressions Trace)as GraphTrace.
 pose proof(loaded_call_pool table input pins mode modeValue AguaCheckerSourceProgram initFuel initName initArgs
  initialLocals initValues s Checked Initialized)as Small.
 exact(retained names levels lists graph fuel index view s values final declaration newView groupBase
  Small Names Lists Expressions Declaration GraphTrace Returned).
Qed.
End AguaLInstallDeclarationMeaning.
Print Assumptions AguaLInstallDeclarationMeaning.loaded.
