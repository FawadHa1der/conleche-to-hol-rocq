(** Execute the full successful cap_check path, including the return,
    from the caller's physical entry and the emitted checker bytes. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes AguaL AguaLPhysicalLayout AguaLCheckLoadedCapacity
  AguaCheckerTable AguaCheckerCapacityStage AguaCheckerInlinedProgram
  X64CheckACapBytes X64CheckACapInput X64LoadedCapCheck X64CapBodyGroups
  X64CheckerCapGroups X64CapBodyBytes X64CapGroupRun X64CapTailRun
  X64CapGuardsRun X64CapEpilogue X64CapELF.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64SetupStoreBytes
  AguaLPhysicalLayout AguaLCheckLoadedCapacity X64CheckACapBytes X64CheckACapInput
  X64LoadedCapCheck X64CapBodyGroups X64CheckerCapGroups X64CapBodyBytes
  X64CapGroupRun X64CapTailRun X64CapGuardsRun X64CapEpilogue X64CapELF.
Open Scope string_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64CapReturn.
Local Opaque checkerTable checkerCapGroups checkerCapacitySlots binaryLength
  AguaCheckerInlinedProgram loaded groupImage.

Lemma body_zero b (P:state -> Prop) s : P s -> bodyRun b 0 P s.
Proof. exact (fun H => H). Qed.
Local Opaque bodyRun.

Lemma cap_body_parts b m :
  BytesAt m (capPC b) capBodyBytes ->
  BytesAt m (capPC b) bodyEntryBytes /\
  BytesAt m (bodyPC b 4) (groupImage checkerCapGroups) /\
  BytesAt m (bodyPC b 6453) capTailBytes /\ EpilogueImage b m.
Proof.
  intro Image. unfold capBodyBytes in Image.
  destruct (bytes_split _ _ _ _ Image) as [Entry Rest].
  change (BytesAt m (bodyPC b 4)
    (groupImage checkerCapGroups ++ capTailBytes ++ epilogueBytes)) in Rest.
  destruct (bytes_split _ _ _ _ Rest) as [Slots Last].
  rewrite body_shift, checker_groups_end in Last.
  destruct (bytes_split _ _ _ _ Last) as [Tail EndBytes].
  rewrite body_shift, cap_tail_size in EndBytes.
  split; [exact Entry|split; [exact Slots|split; [exact Tail|]]].
  apply epilogue_loaded. exact EndBytes.
Qed.

Lemma cap_body_execution b d ret :
  BytesAt (dmem d) (capPC b) capBodyBytes ->
  load 8 (dmem d) (regs d RSP) = Some (U ret) ->
  Forall (guardReady d) checkerCapacitySlots ->
  Forall (fun a => lengthRead d a (binaryLength a)) tails ->
  bodyRun b 968 (CapReturned d ret) (State d (capPC b)).
Proof.
  intros Image Read Ready Reads.
  destruct (cap_body_parts b _ Image) as [Entry [Slots [Tail Exit]]].
  apply (complete_cap_body b 963 d ret Entry Exit Read).
  apply (cap_guards_success b 0 _ (bodyReserved d)).
  - exact Slots.
  - exact Tail.
  - eapply (guards_preserved d); [reflexivity|apply reserved_register; discriminate|exact Ready].
  - eapply (tail_reads_preserved d); [reflexivity|apply reserved_register; discriminate|exact Reads].
  - intros e Frame. apply body_zero. change (bodyPC b 6594 = bodyPC b 6594 /\ Preserved (bodyReserved d) e).
    split; [reflexivity|exact Frame].
Qed.

Theorem at_cap_return b G input pins origin s :
  layoutTable G = checkerTable ->
  AtCapCheck b G (loaded input pins) origin s ->
  BytesAt (dmem (machine s)) (capPC b) capBodyBytes ->
  bodyRun b 968 (CapReturned (machine s) (afterCapCall b)) s /\
  (forall fuel, AguaL.run AguaCheckerInlinedProgram (Datatypes.S fuel) "cap_check"
     [] (loaded input pins) = AguaL.Ok ([W 0],loaded input pins)).
Proof.
  intros Table Entry Image.
  destruct (at_cap_guard_reads b G input pins origin s Table Entry)
    as [Ready [Reads Source]].
  split; [|exact Source].
  pose proof (cap_return _ _ _ _ _ Entry) as Ret.
  pose proof (cap_target _ _ _ _ _ Entry) as At.
  destruct s as [d p]. cbn [pc] in At. subst p.
  exact (cap_body_execution b d _ Image Ret Ready Reads).
Qed.
End X64CapReturn.
Print Assumptions X64CapReturn.at_cap_return.
