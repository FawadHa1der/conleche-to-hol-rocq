(** At the actual driver depth the returned reader value and post-heap
    hold on both source programs. Reattach the first event to the
    existing 50-name history and restart the sibling at the parent depth. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLInlineRun AguaLAbiLayout AguaLAbiBinaryCode
  AguaLCheckLoadedPresize AguaLCheckLoadedNames AguaLCheckLoadedIntern
  AguaLInitialReader AguaLRomNameHistory AguaLRomPairSource
  AguaCheckerInlinedProgram AguaCheckerInlinedData AguaCheckerSourceProgram AguaCheckerInlineProgram
  X64InternalNstr X64NstrPush X64RomVectorMemory X64RomNamesRemaining.
Import ListNotations X64Words AguaL AguaLInlineRun AguaLAbiLayout AguaLAbiBinaryCode
  AguaLCheckLoadedPresize AguaLCheckLoadedNames AguaLCheckLoadedIntern
  AguaLInitialReader AguaLRomNameHistory AguaLRomPairSource
  X64InternalNstr X64NstrPush X64RomVectorMemory X64RomNamesRemaining.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module AguaLInitialReaderAbi.
Local Opaque abiFuelM abiFuel presized nstrPushed AguaCheckerInlinedData0001
  AguaCheckerInlinedProgram AguaCheckerSourceProgram.

Definition firstEvent input pins :=
  Event abiFuelM 1 (W 0) (presized input pins) [W 67108864;W 12] (nstrPushed input pins).
Definition Read input pins :=
  oneName abiFuelM (W 0) (presized input pins) = readerResult (nstrPushed input pins).
Definition ReadOriginal input pins :=
  run AguaCheckerSourceProgram abiFuel "rom_name" [W 0] (presized input pins) =
    readerResult (nstrPushed input pins).

Lemma reader_fuel : (4 <= abiFuelM)%nat.
Proof.
  apply Nat2Z.inj_le. rewrite abi_fuel_binary.
  change (4 <= 4611686018427387902). lia.
Qed.
Theorem actual_reader input pins extra :
  pins = AguaCheckerInlinedData0001 ++ extra ->
  Z.of_nat (List.length pins) < wordModulus -> Read input pins.
Proof.
  intros Match Fits. unfold Read.
  rewrite (initial_reader input pins extra abiFuelM Match Fits).
  rewrite (proj2 (Nat.ltb_ge _ _) reader_fuel). reflexivity.
Qed.

Lemma original_reader input pins : Read input pins -> ReadOriginal input pins.
Proof.
  intro Done. unfold Read, oneName in Done. unfold ReadOriginal.
  pose proof (checker_inlined_run_ref abiFuelM "rom_name" [W 0] (presized input pins)) as Ref.
  rewrite Done, nstr_source_fuel in Ref. exact Ref.
Qed.

Lemma restore_history input pins es r :
  Read input pins ->
  History abiFuelM 50 2 (W 12) (vectorHeap (nstrPushed input pins)) es r ->
  History (Datatypes.S abiFuelM) 51 1 (W 0) (presized input pins)
    (firstEvent input pins :: es) r.
Proof.
  intros Reader Tail.
  exact (StoredName abiFuelM 50 1 (W 0) (presized input pins) [W 67108864;W 12]
    (nstrPushed input pins) es r Reader (proj2 (proj2 (first_room input pins))) Tail).
Qed.

Lemma first_traversal input pins : Read input pins ->
  firstTraversal input pins (Datatypes.S abiFuelM) =
    singleton (walkRest (nstrPushed input pins)).
Proof.
  intro Reader. unfold Read in Reader. unfold firstTraversal.
  rewrite traversal_step, Reader.
  exact (stored_reader input pins abiFuelM (nstrPushed input pins)
    (proj2 (proj2 (first_room input pins)))).
Qed.

Lemma restore_reserved input pins : Read input pins ->
  reservedResult input pins (Datatypes.S abiFuelM) = afterReturned input pins abiFuelM.
Proof. intro Reader. unfold Read in Reader. rewrite at_reader, Reader. reflexivity. Qed.

Record InitialSource input pins : Prop := {
  is_reader : Read input pins;
  is_original : ReadOriginal input pins;
  is_first : firstTraversal input pins (Datatypes.S abiFuelM) =
    singleton (walkRest (nstrPushed input pins));
  is_history : forall es r,
    History abiFuelM 50 2 (W 12) (vectorHeap (nstrPushed input pins)) es r ->
    History (Datatypes.S abiFuelM) 51 1 (W 0) (presized input pins)
      (firstEvent input pins :: es) r;
  is_reserved : reservedResult input pins (Datatypes.S abiFuelM) = afterReturned input pins abiFuelM;
  is_full_call : run AguaCheckerInlinedProgram (Datatypes.S (Datatypes.S abiFuelM))
    "intern_reserved_pins" [] (presized input pins) = afterReturned input pins abiFuelM
}.

Theorem initial_source input pins extra :
  pins = AguaCheckerInlinedData0001 ++ extra ->
  Z.of_nat (List.length pins) < wordModulus -> InitialSource input pins.
Proof.
  intros Match Fits. pose proof (actual_reader input pins extra Match Fits) as Done.
  constructor.
  - exact Done.
  - exact (original_reader input pins Done).
  - exact (first_traversal input pins Done).
  - intros es r. exact (restore_history input pins es r Done).
  - exact (restore_reserved input pins Done).
  - rewrite run_reserved. exact (restore_reserved input pins Done).
Qed.

End AguaLInitialReaderAbi.
