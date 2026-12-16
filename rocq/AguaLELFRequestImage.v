(** The only parameter of the rebuilt file is its background byte
    function. All bytes needed by the request proof come from the
    checked slices. The embedded pins are read from the unmodified
    background, at exactly their original offsets. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ELFMapping X64ELFContent X64ELFSparse
  X64ELFRequestPieces X64CallerBytes X64CallerExecution X64CallerArguments
  X64CallHoare X64ExecutionBound X64OutputSteps X64PLTExecution
  AguaLPhysicalLayout AguaLELFCallerStack AguaLELFCallerReady
  AguaLCheckerImage AguaLELFChecker AguaLELFWholeImage AguaLSourceOutput
  AguaLELFPrintRequest.
Import X64Words X64 X64ELFMapping X64ELFContent X64ELFSparse
  X64ELFRequestPieces X64CallerBytes X64CallerExecution X64CallerArguments
  X64CallHoare X64ExecutionBound X64OutputSteps X64PLTExecution
  AguaLPhysicalLayout AguaLELFCallerStack AguaLELFCallerReady
  AguaLCheckerImage AguaLELFChecker AguaLELFWholeImage AguaLSourceOutput
  AguaLELFPrintRequest.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFRequestImage.

Definition linked (other : Z -> byte) := rebuild pieces other checkerText.
Local Opaque checkerText pieces.

Theorem linked_image other :
  Image (linked other) /\ FileAt (linked other) 1494802 phaseAText.
Proof.
  pose proof (rebuild_correct pieces other checkerText layout checker_extent) as Good.
  destruct (proj1 (pieces_spec _) Good) as
    ((Call & Tail & Guard & Select & Serial & Output & PhaseA) & [PLT Symbols] & DataOK).
  split; [|exact PhaseA]. split.
  - constructor; [apply checker_slices; exact checker_extent|exact Call|exact Tail|exact Guard].
  - exact (conj Select (conj Serial (conj Output (conj PLT (conj Symbols DataOK))))).
Qed.

Theorem linked_exact f :
  Image f -> FileAt f 1494802 phaseAText ->
  extent (linked (octet f)) = extent f /\
  forall p, octet (linked (octet f)) p = octet f p.
Proof.
  intros ([Binary Call Tail Guard] & Select & Serial & Output & PLT & Symbols & DataOK) PhaseA.
  split; [symmetry; exact (exact_extent _ _ Binary)|]. intro p.
  apply (rebuild_same pieces f checkerText p Binary). apply pieces_spec.
  split.
  - exact (conj Call (conj Tail (conj Guard (conj Select (conj Serial (conj Output PhaseA)))))).
  - exact (conj (conj PLT Symbols) DataOK).
Qed.

Lemma same_region f g pos n :
  (forall p, pos <= p < pos + Z.of_nat n -> octet f p = octet g p) ->
  region f pos n = region g pos n.
Proof.
  revert pos. induction n as [|n IH]; intros pos Same; [reflexivity|].
  rewrite Nat2Z.inj_succ in Same. cbn [region]. f_equal.
  - apply Same. lia.
  - apply IH. intros p Range. apply Same. lia.
Qed.

Theorem linked_pins f : filePins (linked (octet f)) = filePins f.
Proof.
  unfold filePins,slice. apply same_region. intros p Range.
  rewrite Z2Nat.id in Range by lia.
  exact (rebuild_pins pieces (octet f) checkerText p layout checker_extent ltac:(lia)).
Qed.

Local Opaque heapBase heapSize stackPointer linked filePins caller pltExecute.

(** No file premise. In particular, the line depends on the original
    pin bytes, with no hypothesis on how they parse. *)
Theorem sequential_file f value input mode rs d :
  Z.of_nat (List.length input) <= 64110976827376 -> jobs mode < 2 ->
  Run (linked (octet f)) value input mode rs d
    (fun _ final _ _ l => regs (machine final) RDX <> W 1 ->
      l = sourceLine input (filePins f)).
Proof.
  intros Space Few.
  rewrite <- (linked_pins f).
  exact (AguaLELFPrintRequest.sequential _ _ _ _ _ _ (proj1 (linked_image _)) Space Few).
Qed.

Corollary default_file f value input rs d :
  Z.of_nat (List.length input) <= 64110976827376 ->
  Run (linked (octet f)) value input (W 0) rs d
    (fun _ final _ _ l => regs (machine final) RDX <> W 1 ->
      l = sourceLine input (filePins f)).
Proof.
  intro Space. apply sequential_file; [exact Space|change (0 < 2); lia].
Qed.

(** The complementary signed path uses the identical reconstructed
    image and the same decoder. This stops at the phase-A callee. *)
Theorem phase_a_file f value input mode rs d :
  Z.of_nat (List.length input) <= 64110976827376 -> 2 <= jobs mode ->
  let start := caller (linked (octet f)) 4194304 value heapBase heapSize inputBase
    stackPointer input mode rs d in
  let next := beforePhaseA 4194304 start mode (address heapBase) (address heapSize) in
  let entry := callState next (site 4194304 1498924) in
  forall bits,
    drive pltExecute 12 (State start (site 4194304 1498871)) bits =
      Some (State entry (site 4194304 1500476),bits) /\
    CallerArgs 4194304 start mode (address heapBase) (address heapSize) next /\
    regs entry R12 = address heapBase /\ regs entry RBX = address heapSize /\
    load 8 (dmem entry) (regs entry RSP) = Some (U (site 4194304 1498924)).
Proof.
  intros Space Many start next entry bits.
  destruct (linked_image (octet f)) as [[Guard [Select _]] PhaseA].
  assert (Above : 2642696 + 4194304 <= Z.of_nat heapBase) by (rewrite heap_address; lia).
  assert (Top : Z.of_nat (stackPointer + 384) < wordModulus).
  { rewrite Nat2Z.inj_add, stack_address. unfold wordModulus. lia. }
  assert (Room : (inputBase + List.length input + 24 <= stackPointer)%nat).
  { apply Nat2Z.inj_le. unfold inputBase.
    rewrite !Nat2Z.inj_add, heap_address, allocation_size, stack_address. lia. }
  destruct (phase_a_entry _ checkerText 4194304 value heapBase heapSize inputBase stackPointer
    input mode rs d (checker_slices_at _ _ Guard) ltac:(lia) Above (Nat.le_refl _) Room Top
    Select PhaseA Many bits) as [Steps Facts].
  exact (conj (lift_caller _ _ _ _ Steps) Facts).
Qed.

End AguaLELFRequestImage.
Print Assumptions AguaLELFRequestImage.linked_image AguaLELFRequestImage.linked_exact
  AguaLELFRequestImage.linked_pins AguaLELFRequestImage.sequential_file
  AguaLELFRequestImage.default_file AguaLELFRequestImage.phase_a_file.
