(** Disjoint constructor record/slot/counter writes leave frontend tables
    unchanged, including their sparse collision and reachability invariants. *)
From Stdlib Require Import ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaMemoLayout AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLFrontTableFrame.
Import X64Words AguaL AguaLArenaMemory AguaLArenaSchema AguaLArenaSchemas
  AguaLArenaMemoLayout AguaLArenaProtectedMemory AguaLArenaProtectedObservations AguaLFrontTableFrame.
Unset Implicit Arguments.
Module AguaLFrontTableStoreFrame.
Theorem front_table_store_frame ra sa ca array counter schema before after :
  StoreFrame ra sa ca before after ->
  array<>ra -> array<>sa -> array<>1%nat ->
  memoArray schema<>ra -> memoArray schema<>sa -> memoArray schema<>1%nat ->
  counter<>ca -> counter<>add ca (W 1) ->
  memoControl schema<>ca -> memoControl schema<>add ca (W 1) ->
  FrontTableFrame array counter schema before after.
Proof.
  intros Frame AR AS AC MR MS MC C0 C1 M0 M1;constructor.
  - apply (frame_arrays _ _ _ _ _ Frame);[exact AR|exact AS|].
    intro Same;apply (f_equal arr) in Same;exact (AC Same).
  - apply (frame_control _ _ _ _ _ Frame);assumption.
  - split.
    + apply (frame_arrays _ _ _ _ _ Frame);[exact MR|exact MS|].
      intro Same;apply (f_equal arr) in Same;exact (MC Same).
    + split;[apply (frame_control _ _ _ _ _ Frame);assumption|apply (frame_sizes _ _ _ _ _ Frame)].
Qed.
Theorem constructor_name_table_frame c before after : ConstructorFrame c before after ->
  FrontTableFrame 64 (W 70) (MemoSchema 72 (W 64)) before after.
Proof.
  intro Frame;eapply front_table_store_frame;[exact Frame| | | | | | | | | |];
    destruct c;discriminate.
Qed.
Theorem constructor_level_table_frame c before after : ConstructorFrame c before after ->
  FrontTableFrame 65 (W 71) (MemoSchema 73 (W 66)) before after.
Proof.
  intro Frame;eapply front_table_store_frame;[exact Frame| | | | | | | | | |];
    destruct c;discriminate.
Qed.
Print Assumptions constructor_name_table_frame.
Print Assumptions constructor_level_table_frame.
End AguaLFrontTableStoreFrame.
