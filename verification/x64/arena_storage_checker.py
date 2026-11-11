#!/usr/bin/env python3
"""Instantiate all initial arena storage relations at actual checker capacity slots."""
import argparse
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    text = '''(** The actual checker capacity list covers both tiers of every one
    of its 19 arena stores.  Combined with the checked presize prefix this
    derives their full empty-store relations, the pool invariant and four
    empty walk memo relations at the real arena-interning entry state. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLBceFacts AguaLCapacity AguaLCapacityStage AguaLAbiInitialHeap
  AguaLPresizeTables AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaInitialStorage
  AguaCheckerTable AguaCheckerAbi AguaCheckerSourceProgram AguaCheckerCapacityStage AguaCheckerPinStage
  AguaCheckerPresizePrefix.
Import ListNotations X64Words AguaL AguaLBceFacts AguaLCapacity AguaLCapacityStage AguaLAbiInitialHeap AguaLPresizeTables
  AguaLArenaHandle AguaLArenaSchema AguaLArenaSchemas AguaLArenaInitialStorage.
Open Scope string_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Definition checkerSlotChecked a := existsb (fun s=>tierEq (capacityArray s) a && capacityCons s) checkerCapacitySlots.
Lemma checker_slot_membership a : checkerSlotChecked a=true -> In (CapacitySlot a true) checkerCapacitySlots.
Proof.
  unfold checkerSlotChecked; intro Checked; apply existsb_exists in Checked.
  destruct Checked as [[b cons] [Member Checked]]; apply andb_true_iff in Checked.
  destruct Checked as [Array Cons]; cbn [capacityArray capacityCons] in Array,Cons.
  apply tierEq_eq in Array; subst b cons; exact Member.
Qed.
Theorem checker_constructor_slots : ConstructorSlots checkerCapacitySlots.
Proof. intro c; split; apply checker_slot_membership; destruct c; vm_compute; reflexivity. Qed.
Local Opaque checkerTable checkerCapacitySlots checkerArenaTail checkerPinROM.
Theorem checker_initial_arena_storage input pins mode value :
  CapacitiesN checkerCapacitySlots (setGlobal (initialHeap checkerTable input pins) mode value) ->
  EmptyArenaStorage (presizeTablesMem (setGlobal (initialHeap checkerTable input pins) mode value) 243 5 28 30).
Proof. apply presized_arena_storage; exact checker_constructor_slots. Qed.
Theorem checker_arena_storage_entry input pins mode value fuel arguments values final :
  run AguaCheckerSourceProgram fuel "check_a" arguments
    (setGlobal (initialHeap checkerTable input pins) mode value)=Ok (values,final) ->
  pins=checkerPinROM++skipn (List.length checkerPinROM) pins /\\
  exists k sig last next,
    fuel=Datatypes.S k /\\ values=retVal sig /\\ final=heap last /\\
    EmptyArenaStorage (heap next) /\\
    heap next=presizeTablesMem (setGlobal (initialHeap checkerTable input pins) mode value) 243 5 28 30 /\\
    step AguaCheckerSourceProgram (exec AguaCheckerSourceProgram k) checkerArenaTail next=Ok (sig,last).
Proof.
  intro Run; destruct (checker_arena_entry input pins mode value fuel arguments values final Run)
    as [Caps [Prefix [k [sig [last [next [Fuel [Values [Final [Heap [Frame [Empty Tail]]]]]]]]]]]].
  split; [exact Prefix|]; exists k,sig,last,next.
  split; [exact Fuel|split; [exact Values|split; [exact Final|split]]].
  - rewrite Heap; apply checker_initial_arena_storage; exact Caps.
  - split; [exact Heap|exact Tail].
Qed.
Print Assumptions checker_arena_storage_entry.
'''
    (args.output/'AguaCheckerArenaStorage.v').write_text(text)
    print('Generated actual initial arena storage specialization.')


if __name__ == '__main__':
    main()
