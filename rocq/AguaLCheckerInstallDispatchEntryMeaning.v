(** Source-only draft. The literal install_step_go entry derives its dispatch
    register values and declaration/pin read frames from the actual reset and
    two successful memory loads. No dispatch-state certificate is supplied. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words.
From ConLeche Require Import X64CompilerBin.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLStage.
From ConLeche Require Import AguaLArenaMemory.
From ConLeche Require Import AguaLFrontIdGet.
From ConLeche Require Import AguaLInstallRowName.
From ConLeche Require Import AguaLInstallStepGoCode.
From ConLeche Require Import AguaCheckerSourceProgram.
From ConLeche Require Import AguaCheckerInstallStepGoEntry.
From ConLeche Require Import AguaCheckerInstallEntryArrayFrame.
Import ListNotations X64Words X64CompilerBin AguaL AguaLStage AguaLArenaMemory
 AguaLFrontIdGet AguaLInstallRowName AguaLInstallStepGoCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W add mul evalBin.
Theorem checker_install_dispatch_entry_meaning fuel index accumulator s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"install_step_go"
  [index;accumulator]s=Ok(values,final)->
 exists k dispatchState signal last,
 fuel=Datatypes.S k/\
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)
  (dispatch "pin_in" "check_decl" "install_value")dispatchState=Ok(signal,last)/\
 values=retVal signal/\final=State(heap last)(locals s)/\
 words(heap dispatchState)(tier0 67)=words(heap s)(tier0 67)/\
 words(heap dispatchState)(tier0 128)=words(heap s)(tier0 128)/\
 locals dispatchState 0%nat=index/\locals dispatchState 1%nat=accumulator/\
 locals dispatchState 2%nat=readWord(heap dispatchState)(tier0 67)(installTagIndex index)/\
 locals dispatchState 3%nat=installName(heap dispatchState)index.
Proof.
 intro Run;destruct(checker_install_step_go_entry fuel index accumulator s values final Run)
 as(k & resetValues & reset & tag & rawName & signal & last & Fuel & Reset & Tag & Name & Dispatch & Values & Final).
 destruct(checker_install_entry_arrays "iw_reset" k[](State(heap s)(localsInit[index;accumulator]))resetValues reset
  ltac:(right;right;right;left;reflexivity)Reset)as[Rows Pins].
 pose proof(@invoke_locals AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"iw_reset"[]
  (State(heap s)(localsInit[index;accumulator]))resetValues reset Reset)as Locals.
 change(locals reset=localsInit[index;accumulator])in Locals.
 pose proof(front_id_ld64(heap reset)(tier0 67)(add(W 1)(mul(W 8)index))tag Tag)as TagRead.
 pose proof(front_id_ld64(heap reset)(tier0 67)(add(W 2)(mul(W 8)index))rawName Name)as NameRead.
 change(readWord(heap reset)(tier0 67)(installTagIndex index)=tag)in TagRead.
 change(readWord(heap reset)(tier0 67)(installNameIndex index)=rawName)in NameRead.
 exists k,(setLoc(setLoc(setLocs reset[6%nat]resetValues)2 tag)3(evalBin BAnd rawName(W 4294967295))),signal,last.
 split;[exact Fuel|split;[exact Dispatch|split;[exact Values|split;[exact Final|]]]].
 split;[cbn[heap setLoc setLocs];exact Rows|].
 split;[cbn[heap setLoc setLocs];exact Pins|].
 split;[cbn[locals setLoc setLocs hd tl Nat.eqb];rewrite Locals;reflexivity|].
 split;[cbn[locals setLoc setLocs hd tl Nat.eqb];rewrite Locals;reflexivity|].
 split.
 - cbn[locals heap setLoc setLocs hd tl Nat.eqb];symmetry;exact TagRead.
 - cbn[locals heap setLoc setLocs hd tl Nat.eqb];unfold installName;rewrite NameRead;reflexivity.
Qed.
Print Assumptions checker_install_dispatch_entry_meaning.
