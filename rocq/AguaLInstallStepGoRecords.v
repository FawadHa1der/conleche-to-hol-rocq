(** Source-only follow-up. Actual install_step_go execution supplies reset,
    physical loads, branch selection, selected invocation and final return.
    Capacity is derived from checked ABI initialization and preserved through
    the actual reset/pin calls. Semantic graph extension is not assumed here;
    this theorem reports physical record words, not source denotation. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words.
From ConLeche Require Import X64CompilerBin.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLAbiLayout.
From ConLeche Require Import AguaLAbiInitialHeap.
From ConLeche Require Import AguaLErecAllocMeaning.
From ConLeche Require Import AguaLErecInitializedPool.
From ConLeche Require Import AguaLInstallStepGoCode.
From ConLeche Require Import AguaLInstallDispatchRecords.
From ConLeche Require Import AguaCheckerInstallStepGoEntry.
From ConLeche Require Import AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLAbiLayout AguaLAbiInitialHeap
 AguaLErecAllocMeaning AguaLErecInitializedPool AguaLInstallStepGoCode AguaLInstallDispatchRecords.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLInstallStepGoRecords.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem pool fuel index view s values final:
 PoolSmall(heap s)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"install_step_go"
  [index;view]s=Ok(values,final)->
 exists k,fuel=Datatypes.S k/\ReturnRecords k index view values(heap final).
Proof.
 intros Small Run.
 destruct(checker_install_step_go_entry fuel index view s values final Run)
  as(k & resetValues & reset & tag & rawName & signal & last & Fuel & Reset & Tag & Name & Dispatch & Values & Final).
 pose proof(call_pool AguaCheckerSourceProgram k "iw_reset"[]
  (State(heap s)(localsInit[index;view]))resetValues reset Reset Small)as ResetSmall.
 pose proof(@ConLeche.AguaLStage.AguaLStage.invoke_locals AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"iw_reset"[]
  (State(heap s)(localsInit[index;view]))resetValues reset Reset)as Locals.
 set(entry:=setLoc(setLoc(setLocs reset[6%nat]resetValues)2 tag)3(evalBin BAnd rawName(W 4294967295))).
 assert(EntrySmall:PoolSmall(heap entry))by exact ResetSmall.
 assert(Index:locals entry 0%nat=index).
 { unfold entry;cbn[setLoc setLocs locals hd tl Nat.eqb];rewrite Locals;reflexivity. }
 assert(View:locals entry 1%nat=view).
 { unfold entry;cbn[setLoc setLocs locals hd tl Nat.eqb];rewrite Locals;reflexivity. }
 pose proof(AguaLInstallDispatchRecords.execution k entry signal last EntrySmall Dispatch)as Records.
 rewrite Index,View in Records;exists k;split;[exact Fuel|].
 rewrite Values,Final;exact Records.
Qed.
Theorem loaded initFuel initName initArgs table input pins mode modeValue initialLocals initValues
 fuel index view s values final:
 abiTabOk table=true->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram initFuel)initName initArgs
  (State(setGlobal(initialHeap table input pins)mode modeValue)initialLocals)=Ok(initValues,s)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"install_step_go"
  [index;view]s=Ok(values,final)->
 exists k,fuel=Datatypes.S k/\ReturnRecords k index view values(heap final).
Proof.
 intros Checked Initialized Run;apply(pool fuel index view s values final);[|exact Run].
 exact(loaded_call_pool table input pins mode modeValue AguaCheckerSourceProgram initFuel initName initArgs
  initialLocals initValues s Checked Initialized).
Qed.
End AguaLInstallStepGoRecords.
Print Assumptions AguaLInstallStepGoRecords.loaded.
