From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLAbiLayout.
From ConLeche Require Import AguaLAbiInitialHeap.
From ConLeche Require Import AguaCheckerErecAlloc.
From ConLeche Require Import AguaCheckerSourceProgram.
From ConLeche Require Import AguaCheckerSourcePart015.
From ConLeche Require Import AguaLErecVgCode.
From ConLeche Require Import AguaLErecVgEntry.
Import ListNotations X64Words AguaL AguaLAbiLayout AguaLAbiInitialHeap AguaLErecVgCode.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_erec_vg_definition:
 AguaCheckerSourceFn0481=vgFunction "erec_alloc".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_erec_vg_lookup:
 lookup AguaCheckerSourceProgram "erec_vg"=Some(vgFunction "erec_alloc").
Proof. rewrite <-checker_erec_vg_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Definition checker_erec_vg_initialized_reservation
 initFuel initName initArgs table input pins mode modeValue initialLocals initValues
 fuel pointer kind s values final
 (Checked:abiTabOk table=true)
 (Initialized:invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram initFuel)initName initArgs
  (State(setGlobal(initialHeap table input pins)mode modeValue)initialLocals)=Ok(initValues,s))
 (Run:invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"erec_vg"[pointer;kind]s=Ok(values,final)) :=
 AguaLErecVgEntry.loaded AguaCheckerSourceProgram initFuel initName initArgs table input pins mode modeValue
  initialLocals initValues fuel "erec_vg" "erec_alloc" pointer kind s values final
  Checked Initialized checker_erec_vg_lookup checker_erec_alloc_lookup Run.
Print Assumptions checker_erec_vg_initialized_reservation.
