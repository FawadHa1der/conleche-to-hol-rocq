(** The cap_check stack reservation and successful return. An independent
    guard theorem supplies the middle execution; it must preserve memory,
    vectors and every register except RAX/RBX/RCX. The four-step epilogue
    skips the unused zero block and reads the original CALL return word.
    All instruction fetches use the current data memory. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith
  micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64CallHoare X64CompilerBin X64SetupStoreBytes X64CheckACapBytes X64CheckModeBytes
  X64CapBodyBytes X64CapGroupRun.
Import ListNotations X64Words X64 X64Proofs X64Memory X64MemoryFrames
  X64CallHoare X64CompilerBin X64SetupStoreBytes X64CheckACapBytes X64CheckModeBytes
  X64CapBodyBytes X64CapGroupRun.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64CapEpilogue.

Definition bodyReserved d :=
  let old := regs d RSP in
  setReg (setFlags d (subFlags old (W 8) (sub old (W 8)))) RSP (sub old (W 8)).
Definition bodyReleased d :=
  let zero := setReg d RAX (W 0) in
  let old := regs zero RSP in
  setReg (setFlags zero (addFlags (W 8) old (add (W 8) old))) RSP (add (W 8) old).
Definition bodyReturned d :=
  setReg (bodyReleased d) RSP (add (regs (bodyReleased d) RSP) (W 8)).

Definition epilogueBytes :=
  bodyZeroBytes ++ bodySkipBytes ++ bodyZeroBytes ++ bodyRestoreBytes ++ bodyRetBytes.
Definition EpilogueImage b m :=
  BytesAt m (bodyPC b 6594) (bodyZeroBytes ++ bodySkipBytes) /\
  BytesAt m (bodyPC b 6610) (bodyRestoreBytes ++ bodyRetBytes).

Lemma body_offset b i j : offset (bodyPC b i) j = bodyPC b (i+j).
Proof. unfold bodyPC. apply offset_add. Qed.

Lemma epilogue_loaded b m :
  BytesAt m (bodyPC b 6594) epilogueBytes -> EpilogueImage b m.
Proof.
  intro Loaded. split.
  - pose proof (subpiece_loaded m (bodyPC b 6594) epilogueBytes 0 9 Loaded) as Code.
    rewrite offset_zero in Code. exact Code.
  - pose proof (subpiece_loaded m (bodyPC b 6594) epilogueBytes 16 5 Loaded) as Code.
    rewrite body_offset in Code. exact Code.
Qed.

Lemma reserved_register d r : r <> RSP -> regs (bodyReserved d) r = regs d r.
Proof.
  intro Other. unfold bodyReserved. cbn [regs setReg setFlags].
  now rewrite putReg_other by exact Other.
Qed.

Theorem actual_body_entry b n Q d :
  BytesAt (dmem d) (capPC b) bodyEntryBytes ->
  bodyRun b n Q (State (bodyReserved d) (bodyPC b 4)) ->
  bodyRun b (Datatypes.S n) Q (State d (capPC b)).
Proof.
  intros Code Next. eapply body_step.
  - exact (fetch_loaded b (dmem d) (capPC b) bodyEntryBytes
      (Bin Sub (Reg RSP) (Imm 8)) 4 (entry_encoding b (capPC b)) Code).
  - cbn [interp readOp]. rewrite readReg64,writeReg64. exact Next.
Qed.

(** This lemma exposes the exact final data state. Its read premise is
    later transported from the incoming CALL slot using Preserved. *)
Lemma epilogue_steps b d ret (Q : state -> Prop) :
  EpilogueImage b (dmem d) ->
  load 8 (dmem d) (regs (bodyReleased d) RSP) = Some (U ret) ->
  Q (State (bodyReturned d) ret) ->
  bodyRun b 4 Q (State d (bodyPC b 6594)).
Proof.
  intros [First Last] Read Next.
  destruct (bytes_split _ _ _ _ First) as [Zero Skip].
  destruct (bytes_split _ _ _ _ Last) as [Restore Return].
  change (BytesAt (dmem d) (offset (bodyPC b 6594) 7) bodySkipBytes) in Skip.
  rewrite body_offset in Skip.
  change (BytesAt (dmem d) (offset (bodyPC b 6610) 4) bodyRetBytes) in Return.
  eapply body_step.
  - exact (fetch_loaded b (dmem d) (bodyPC b 6594) bodyZeroBytes
      (Mov64 (Reg RAX) (Imm 0)) 7 (zero_encoding b (bodyPC b 6594)) Zero).
  - cbn [interp readOp]. rewrite writeReg64. cbn [All]. rewrite body_offset.
    change (bodyRun b 3 Q (State (setReg d RAX (W 0)) (bodyPC b 6601))).
    eapply body_step.
    + exact (fetch_loaded b (dmem d) (bodyPC b 6601) bodySkipBytes
        (Jump ".Lca_cap_check_0R") 2 (skip_encoding b) Skip).
    + change (bodyRun b 2 Q (State (setReg d RAX (W 0)) (bodyPC b 6610))).
      eapply body_step.
      * exact (fetch_loaded b (dmem d) (bodyPC b 6610) bodyRestoreBytes
          (Bin Add (Reg RSP) (Imm 8)) 4 (restore_encoding b (bodyPC b 6610)) Restore).
      * cbn [interp readOp]. rewrite readReg64,writeReg64. cbn [All].
        change (bodyRun b 1 Q (State (bodyReleased d) (offset (bodyPC b 6610) 4))).
        eapply body_step.
        -- exact (fetch_loaded b (dmem d) (offset (bodyPC b 6610) 4) bodyRetBytes
             Ret 1 (return_encoding b (offset (bodyPC b 6610) 4)) Return).
        -- cbn [interp]. apply readMem_wp. exists (U ret).
           split; [exact Read|rewrite W_U; exact Next].
Qed.

Lemma released_stack origin d : Preserved (bodyReserved origin) d ->
  regs (bodyReleased d) RSP = regs origin RSP.
Proof.
  intro Frame. change (add (W 8) (regs d RSP) = regs origin RSP).
  rewrite (same_registers _ _ Frame RSP) by discriminate.
  change (add (W 8) (callSP origin) = regs origin RSP).
  rewrite add_comm. apply call_return_stack.
Qed.

Record CapReturned origin ret s : Prop := {
  returned_pc : pc s = ret;
  returned_zero : regs (machine s) RAX = W 0;
  returned_stack : regs (machine s) RSP = add (regs origin RSP) (W 8);
  returned_frame : Preserved
    (setReg origin RSP (add (regs origin RSP) (W 8))) (machine s)
}.

Lemma returned_fields origin d ret : Preserved (bodyReserved origin) d ->
  CapReturned origin ret (State (bodyReturned d) ret).
Proof.
  intro Frame. constructor.
  - reflexivity.
  - reflexivity.
  - change (add (regs (bodyReleased d) RSP) (W 8) = add (regs origin RSP) (W 8)).
    now rewrite (released_stack origin d Frame).
  - constructor.
    + change (dmem d = dmem origin). exact (same_memory _ _ Frame).
    + change (zmms d = zmms origin). exact (same_vectors _ _ Frame).
    + intros r A B C. destruct (reg_eq_dec r RSP) as [At|Other].
      * subst r. change (add (regs (bodyReleased d) RSP) (W 8) =
          add (regs origin RSP) (W 8)).
        now rewrite (released_stack origin d Frame).
      * unfold bodyReturned,bodyReleased. cbn [machine regs setReg setFlags].
        repeat rewrite putReg_other by assumption.
        rewrite (same_registers _ _ Frame r A B C).
        apply reserved_register. exact Other.
Qed.

Theorem actual_body_epilogue b origin d ret :
  EpilogueImage b (dmem origin) ->
  load 8 (dmem origin) (regs origin RSP) = Some (U ret) ->
  Preserved (bodyReserved origin) d ->
  bodyRun b 4 (CapReturned origin ret) (State d (bodyPC b 6594)).
Proof.
  intros Code Read Frame. apply (epilogue_steps b d ret).
  - rewrite (same_memory _ _ Frame). exact Code.
  - rewrite (same_memory _ _ Frame), (released_stack origin d Frame). exact Read.
  - exact (returned_fields origin d ret Frame).
Qed.

Lemma body_continue b n k (P Q : state -> Prop) s :
  bodyRun b n P s -> (forall t, P t -> bodyRun b k Q t) ->
  bodyRun b (n+k) Q s.
Proof.
  revert s. induction n as [|n IH]; intros s Run Next.
  - apply Next. exact Run.
  - cbn [bodyRun] in Run |- *. eapply All_mono; [|exact Run].
    intros t Prefix. apply IH; assumption.
Qed.

(** The middle theorem is supplied by the independently proved guard
    sequence. No guard success or decoded-instruction equation is added
    to the entry or return contracts. *)
Theorem complete_cap_body b n d ret :
  BytesAt (dmem d) (capPC b) bodyEntryBytes -> EpilogueImage b (dmem d) ->
  load 8 (dmem d) (regs d RSP) = Some (U ret) ->
  bodyRun b n
    (fun s => pc s = bodyPC b 6594 /\ Preserved (bodyReserved d) (machine s))
    (State (bodyReserved d) (bodyPC b 4)) ->
  bodyRun b (Datatypes.S (n+4)) (CapReturned d ret) (State d (capPC b)).
Proof.
  intros Entry Epilogue Read Guards. apply actual_body_entry; [exact Entry|].
  eapply body_continue; [exact Guards|].
  intros [ready here] [At Frame]. cbn [pc machine] in At,Frame. subst here.
  exact (actual_body_epilogue b d ready ret Epilogue Read Frame).
Qed.

Corollary returned_call_stack caller ret s :
  CapReturned (callState caller ret) ret s -> regs (machine s) RSP = regs caller RSP.
Proof.
  intro Result. rewrite (returned_stack _ _ _ Result),call_stack.
  apply call_return_stack.
Qed.

Lemma complete_step_count : (1 + 963 + 4 = 968)%nat.
Proof. reflexivity. Qed.
End X64CapEpilogue.
Print Assumptions X64CapEpilogue.actual_body_entry.
Print Assumptions X64CapEpilogue.actual_body_epilogue.
Print Assumptions X64CapEpilogue.complete_cap_body.
