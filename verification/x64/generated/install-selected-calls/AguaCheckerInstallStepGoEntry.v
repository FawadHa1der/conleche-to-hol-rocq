From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words.
From ConLeche Require Import X64CompilerBin.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLInstallStepGoCode.
From ConLeche Require Import AguaLInstallStepGoEntry.
From ConLeche Require Import AguaCheckerSourceProgram.
From ConLeche Require Import AguaCheckerSourcePart025.
Import ListNotations X64Words X64CompilerBin AguaL AguaLInstallStepGoCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_install_step_go_definition:
 AguaCheckerSourceFn0805=entryFunction "iw_reset" "pin_in" "check_decl" "install_value".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_install_step_go_lookup:
 lookup AguaCheckerSourceProgram "install_step_go"=
 Some(entryFunction "iw_reset" "pin_in" "check_decl" "install_value").
Proof. rewrite <-checker_install_step_go_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Theorem checker_install_step_go_entry fuel index accumulator s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"install_step_go"[index;accumulator]s=Ok(values,final)->
 exists k resetValues reset tag rawName signal last,
 fuel=Datatypes.S k/\
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)"iw_reset"[](State(heap s)(localsInit[index;accumulator]))=Ok(resetValues,reset)/\
 ld64(heap reset)(tier0 67)(add(W 1)(mul(W 8)index))=Ok tag/\
 ld64(heap reset)(tier0 67)(add(W 2)(mul(W 8)index))=Ok rawName/\
 step AguaCheckerSourceProgram(exec AguaCheckerSourceProgram k)(dispatch "pin_in" "check_decl" "install_value")
  (setLoc(setLoc(setLocs reset[6%nat]resetValues)2 tag)3(evalBin BAnd rawName(W 4294967295)))=Ok(signal,last)/\
 values=retVal signal/\final=State(heap last)(locals s).
Proof.
 intro Run;exact(AguaLInstallStepGoEntry.execution AguaCheckerSourceProgram fuel "install_step_go"
  "iw_reset" "pin_in" "check_decl" "install_value" index accumulator s values final checker_install_step_go_lookup Run).
Qed.
Print Assumptions checker_install_step_go_entry.
