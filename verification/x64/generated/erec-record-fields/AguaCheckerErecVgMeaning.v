From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words.
From ConLeche Require Import AguaL.
From ConLeche Require Import AguaLArenaMemory.
From ConLeche Require Import AguaLAbiLayout.
From ConLeche Require Import AguaLAbiInitialHeap.
From ConLeche Require Import AguaCheckerErecAlloc.
From ConLeche Require Import AguaCheckerSourceProgram.
From ConLeche Require Import AguaCheckerErecVg.
From ConLeche Require Import AguaLErecVgMeaning.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLAbiLayout AguaLAbiInitialHeap.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke U W.
Definition checker_erec_vg_initialized_fields
 initFuel initName initArgs table input pins mode modeValue initialLocals initValues
 fuel pointer kind s values final
 (Checked:abiTabOk table=true)
 (Initialized:invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram initFuel)initName initArgs
  (State(setGlobal(initialHeap table input pins)mode modeValue)initialLocals)=Ok(initValues,s))
 (Owned:U pointer+8<=U(readWord(heap s)(tier0 1)(W 129)))
 (Run:invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"erec_vg"[pointer;kind]s=Ok(values,final)) :=
 AguaLErecVgMeaning.loaded AguaCheckerSourceProgram initFuel initName initArgs table input pins mode modeValue
  initialLocals initValues fuel "erec_vg" "erec_alloc" pointer kind s values final
  Checked Initialized checker_erec_vg_lookup checker_erec_alloc_lookup Owned Run.
Print Assumptions checker_erec_vg_initialized_fields.
