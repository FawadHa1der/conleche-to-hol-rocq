From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLAbiLayout.
From ConLeche Require Import AguaLAbiInitialHeap.
From ConLeche Require Import AguaCheckerErecAlloc.
From ConLeche Require Import AguaCheckerSourceProgram.
From ConLeche Require Import AguaCheckerSourcePart014.
From ConLeche Require Import AguaCheckerDlpCopy.
From ConLeche Require Import AguaLErecCiCode.
From ConLeche Require Import AguaLErecCiReservations.
Import ListNotations X64Words AguaL AguaLAbiLayout AguaLAbiInitialHeap AguaLErecCiCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_erec_ci_definition:
 AguaCheckerSourceFn0473=ciFunction "erec_alloc" "dlp_copy".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_erec_ci_lookup:
 lookup AguaCheckerSourceProgram "erec_ci"=Some(ciFunction "erec_alloc" "dlp_copy").
Proof. rewrite <-checker_erec_ci_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Definition checker_erec_ci_initialized_reservations
 initFuel initName initArgs table input pins mode modeValue initialLocals initValues
 fuel index kind s values final
 (Checked:abiTabOk table=true)
 (Initialized:invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram initFuel)initName initArgs
  (State(setGlobal(initialHeap table input pins)mode modeValue)initialLocals)=Ok(initValues,s))
 (Run:invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"erec_ci"[index;kind]s=Ok(values,final)) :=
 AguaLErecCiReservations.loaded AguaCheckerSourceProgram initFuel initName initArgs table input pins mode modeValue
  initialLocals initValues fuel "erec_ci" "erec_alloc" "dlp_copy" index kind s values final
  Checked Initialized checker_erec_ci_lookup checker_erec_alloc_lookup checker_dlp_copy_lookup Run.
Print Assumptions checker_erec_ci_initialized_reservations.
