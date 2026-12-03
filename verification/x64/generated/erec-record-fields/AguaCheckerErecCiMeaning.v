From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLArenaMemory.
From ConLeche Require Import AguaLAbiLayout.
From ConLeche Require Import AguaLAbiInitialHeap.
From ConLeche Require Import AguaCheckerErecAlloc.
From ConLeche Require Import AguaCheckerSourceProgram.
From ConLeche Require Import AguaCheckerDlpCopy.
From ConLeche Require Import AguaCheckerErecCi.
From ConLeche Require Import AguaLErecCiMeaning.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLAbiLayout AguaLAbiInitialHeap.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Definition checker_erec_ci_initialized_fields
 initFuel initName initArgs table input pins mode modeValue initialLocals initValues
 fuel index kind s values final
 (Checked:abiTabOk table=true)
 (Initialized:invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram initFuel)initName initArgs
  (State(setGlobal(initialHeap table input pins)mode modeValue)initialLocals)=Ok(initValues,s))
 (Run:invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"erec_ci"[index;kind]s=Ok(values,final)) :=
 AguaLErecCiMeaning.loaded AguaCheckerSourceProgram initFuel initName initArgs table input pins mode modeValue
  initialLocals initValues fuel "erec_ci" "erec_alloc" "dlp_copy" index kind s values final
  Checked Initialized checker_erec_ci_lookup checker_erec_alloc_lookup checker_dlp_copy_lookup Run.
Print Assumptions checker_erec_ci_initialized_fields.
