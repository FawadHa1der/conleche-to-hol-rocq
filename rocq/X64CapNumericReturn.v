(** Place the authenticated 6,615-byte body and run through RET.
    The register-only guard frame transports the physical return slot.
    The skipped second zero block is loaded but never executed. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64SetupStoreBytes X64CheckACapBytes X64CheckACapInput
  X64CapBodyGroups X64CheckerCapGroups X64CapBodyBytes X64CapGroupRun
  X64CapTailRun X64CapGuardsRun X64CapEpilogue X64CapELF X64LoadedCapCheck
  X64StoreNumericSplit X64CapNumericSeries X64CapNumericGuards
  AguaL AguaLPhysicalLayout AguaLCheckLoadedCapacity
  AguaCheckerTable AguaCheckerCapacityStage AguaCheckerInlinedProgram.
Import ListNotations X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64SetupStoreBytes X64CheckACapBytes X64CheckACapInput
  X64CapBodyGroups X64CheckerCapGroups X64CapBodyBytes X64CapGroupRun
  X64CapTailRun X64CapGuardsRun X64CapEpilogue X64CapELF X64LoadedCapCheck
  X64StoreNumericSplit X64CapNumericSeries X64CapNumericGuards
  AguaLPhysicalLayout AguaLCheckLoadedCapacity.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64CapNumericReturn.
Local Opaque checkerTable checkerCapGroups checkerCapacitySlots binaryLength
  AguaCheckerInlinedProgram loaded groupImage.

Definition EndLocated b m :=
  Located b m (bodyPC b 6594) (bodyZeroBytes ++ bodySkipBytes) /\
  Located b m (bodyPC b 6610) (bodyRestoreBytes ++ bodyRetBytes).

Lemma locate_body b m :
  CapFits b -> BytesAt m (capPC b) capBodyBytes -> Located b m (capPC b) capBodyBytes.
Proof.
  intros [Lo Hi] Bytes. split; [exact Bytes|].
  assert (Size : Z.of_nat (List.length capBodyBytes) = 6615).
  { rewrite cap_body_size. vm_compute. reflexivity. }
  intros i I. apply Nat2Z.inj_lt in I. rewrite Size in I.
  change (InText b (bodyPC b i)). unfold InText.
  rewrite body_address, U_W, Z.mod_small by lia. lia.
Qed.

Lemma locate_parts b m :
  Located b m (capPC b) capBodyBytes ->
  Located b m (capPC b) bodyEntryBytes /\
  Located b m (bodyPC b 4) (groupImage checkerCapGroups) /\
  Located b m (bodyPC b 6453) capTailBytes /\ EndLocated b m.
Proof.
  intro AllBytes. unfold capBodyBytes in AllBytes.
  destruct (located_split _ _ _ _ _ AllBytes) as [Entry Rest].
  change (Located b m (bodyPC b 4)
    (groupImage checkerCapGroups ++ capTailBytes ++ epilogueBytes)) in Rest.
  destruct (located_split _ _ _ _ _ Rest) as [Slots Last].
  rewrite body_shift, checker_groups_end in Last.
  destruct (located_split _ _ _ _ _ Last) as [Tail EndBytes].
  rewrite body_shift, cap_tail_size in EndBytes.
  split; [exact Entry|split; [exact Slots|split; [exact Tail|]]].
  change (Located b m (bodyPC b 6594) epilogueBytes) in EndBytes.
  unfold epilogueBytes in EndBytes. rewrite app_assoc in EndBytes.
  destruct (located_split _ _ _ (bodyZeroBytes ++ bodySkipBytes) _ EndBytes) as [First More].
  destruct (located_split _ _ _ bodyZeroBytes _ More) as [_ Final].
  rewrite offset_add, body_shift in Final. exact (conj First Final).
Qed.

Theorem paired_body_entry b n Q d :
  Located b (dmem d) (capPC b) bodyEntryBytes ->
  BodyTrace b n Q (State (bodyReserved d) (bodyPC b 4)) ->
  BodyTrace b (Datatypes.S n) Q (State d (capPC b)).
Proof.
  intros Code Next. eapply joint_step.
  - exact (joint_loaded b (dmem d) (capPC b) bodyEntryBytes
      (Bin Sub (Reg RSP) (Imm 8)) 4 (joint_entry b (capPC b)) Code).
  - cbn [interp readOp]. rewrite readReg64,writeReg64. exact Next.
Qed.

(** This lemma exposes the exact final data state. Its read premise is
    later transported from the incoming CALL slot using Preserved. *)
Lemma paired_epilogue_steps b d ret (Q : state -> Prop) :
  EndLocated b (dmem d) ->
  load 8 (dmem d) (regs (bodyReleased d) RSP) = Some (U ret) ->
  Q (State (bodyReturned d) ret) ->
  BodyTrace b 4 Q (State d (bodyPC b 6594)).
Proof.
  intros [First Last] Read Next.
  destruct (located_split _ _ _ _ _ First) as [Zero Skip].
  destruct (located_split _ _ _ _ _ Last) as [Restore Return].
  change (Located b (dmem d) (offset (bodyPC b 6594) 7) bodySkipBytes) in Skip.
  rewrite body_offset in Skip.
  change (Located b (dmem d) (offset (bodyPC b 6610) 4) bodyRetBytes) in Return.
  eapply joint_step.
  - exact (joint_loaded b (dmem d) (bodyPC b 6594) bodyZeroBytes
      (Mov64 (Reg RAX) (Imm 0)) 7 (joint_zero b (bodyPC b 6594)) Zero).
  - cbn [interp readOp]. rewrite writeReg64. cbn [All]. rewrite body_offset.
    change (BodyTrace b 3 Q (State (setReg d RAX (W 0)) (bodyPC b 6601))).
    eapply joint_step.
    + exact (joint_loaded b (dmem d) (bodyPC b 6601) bodySkipBytes
        (Jump ".Lca_cap_check_0R") 2 (joint_skip b) Skip).
    + change (BodyTrace b 2 Q (State (setReg d RAX (W 0)) (bodyPC b 6610))).
      eapply joint_step.
      * exact (joint_loaded b (dmem d) (bodyPC b 6610) bodyRestoreBytes
          (Bin Add (Reg RSP) (Imm 8)) 4 (joint_restore b (bodyPC b 6610)) Restore).
      * cbn [interp readOp]. rewrite readReg64,writeReg64. cbn [All].
        change (BodyTrace b 1 Q (State (bodyReleased d) (offset (bodyPC b 6610) 4))).
        eapply joint_step.
        -- exact (joint_loaded b (dmem d) (offset (bodyPC b 6610) 4) bodyRetBytes
             Ret 1 (joint_return b (offset (bodyPC b 6610) 4)) Return).
        -- cbn [interp]. apply readMem_wp. exists (U ret).
           split; [exact Read|rewrite W_U; exact Next].
Qed.

Theorem paired_body_epilogue b origin d ret :
  EndLocated b (dmem origin) ->
  load 8 (dmem origin) (regs origin RSP) = Some (U ret) ->
  Preserved (bodyReserved origin) d ->
  BodyTrace b 4 (CapReturned origin ret) (State d (bodyPC b 6594)).
Proof.
  intros Code Read Frame. apply (paired_epilogue_steps b d ret).
  - rewrite (same_memory _ _ Frame). exact Code.
  - rewrite (same_memory _ _ Frame), (released_stack origin d Frame). exact Read.
  - exact (returned_fields origin d ret Frame).
Qed.


Local Opaque BodyTrace capBodyBytes.
Theorem aligned_capacity b d ret :
  Located b (dmem d) (capPC b) capBodyBytes ->
  load 8 (dmem d) (regs d RSP) = Some (U ret) ->
  Forall (guardReady d) checkerCapacitySlots ->
  Forall (fun a => lengthRead d a (binaryLength a)) tails ->
  BodyTrace b 968 (CapReturned d ret) (State d (capPC b)).
Proof.
  intros Image Read Ready Reads.
  destruct (locate_parts b _ Image) as [Entry [Slots [Tail Exit]]].
  apply paired_body_entry; [exact Entry|].
  apply (aligned_cap_guards_success b 4 _ (bodyReserved d)).
  - exact Slots.
  - exact Tail.
  - eapply (guards_preserved d); [reflexivity|apply reserved_register; discriminate|exact Ready].
  - eapply (tail_reads_preserved d); [reflexivity|apply reserved_register; discriminate|exact Reads].
  - intros e Frame. exact (paired_body_epilogue b d e ret Exit Read Frame).
Qed.

Theorem matched_cap_return b G input pins origin s :
  CapFits b -> layoutTable G = checkerTable ->
  AtCapCheck b G (loaded input pins) origin s ->
  BytesAt (dmem (machine s)) (capPC b) capBodyBytes ->
  BodyTrace b 968 (CapReturned (machine s) (afterCapCall b)) s /\
  (forall fuel, AguaL.run AguaCheckerInlinedProgram (Datatypes.S fuel) "cap_check"
     [] (loaded input pins) = AguaL.Ok ([W 0],loaded input pins)).
Proof.
  intros Fits Table Entry Bytes.
  destruct (at_cap_guard_reads b G input pins origin s Table Entry)
    as [Ready [Reads Source]].
  split; [|exact Source].
  pose proof (cap_return _ _ _ _ _ Entry) as Ret.
  pose proof (cap_target _ _ _ _ _ Entry) as At.
  destruct s as [d p]. cbn [pc] in At. subst p.
  exact (aligned_capacity b d _ (locate_body b _ Fits Bytes) Ret Ready Reads).
Qed.
End X64CapNumericReturn.
