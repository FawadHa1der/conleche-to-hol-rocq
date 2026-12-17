(** Run the existing general compiler theorem for all 51 names from
    the actual call site. The four possible compiler exit PCs are outside
    the first-miss intervals. Thus the very same numeric execution must
    include the 104-step prefix, even on error or exhaustion. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64NumericExecution X64SetupStoreBytes
  X64TextImage X64InternalImage X64CheckModeFrame X64StoreNumericSplit X64InternEntryBytes
  X64InternEntrySteps X64RomNamesBytes X64RomNamesHead X64DriverRomBlock
  X64DriverRomStringExit X64RomNamesLoop X64RomNamesRemaining X64NstrPush
  X64ReaderNumericStep X64ReaderNumericCut X64PresizeNumericFields
  AguaLPhysicalLayout AguaLAbiLayout AguaLAbiBinaryCode AguaLCheckerImage
  AguaLInitialReaderAbi AguaLCheckLoadedPresize AguaLCheckLoadedIntern
  AguaLCheckLoadedNames
  AguaL AguaCheckerTable.
Import ListNotations X64Words X64 X64ExecutionBound X64NumericExecution X64SetupStoreBytes
  X64TextImage X64InternalImage X64CheckModeFrame X64StoreNumericSplit X64InternEntryBytes
  X64InternEntrySteps X64RomNamesBytes X64RomNamesHead X64DriverRomBlock
  X64DriverRomStringExit X64RomNamesLoop X64RomNamesRemaining X64NstrPush
  X64ReaderNumericStep X64ReaderNumericCut X64PresizeNumericFields
  AguaLPhysicalLayout AguaLAbiLayout AguaLAbiBinaryCode AguaLCheckerImage
  AguaLInitialReaderAbi AguaLCheckLoadedPresize AguaLCheckLoadedIntern
  AguaLCheckLoadedNames.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64FirstNumericTraversal.
Local Opaque drive numericExecute checkerTable checkerText presized abiFuelM nstrPushed.

Definition FirstNamesExit b G input pins n z :=
  NamesExit b G (Datatypes.S abiFuelM) (W 0) 51 1 (presized input pins)
    (machine n) (afterRomNamesCall b) z.

Local Lemma singleton_injective r s : singleton r = singleton s -> r = s.
Proof.
  intro H. destruct r as [[v h]|e], s as [[w m]|f]; cbn [singleton] in H; congruence.
Qed.

Lemma first_walk input pins :
  InitialSource input pins ->
  loopRun (Datatypes.S abiFuelM) (W 0) 51 1 (presized input pins) =
    walkRest (nstrPushed input pins).
Proof.
  intro Source. pose proof (is_first _ _ Source) as First.
  unfold firstTraversal in First. rewrite run_names in First.
  apply singleton_injective. exact First.
Qed.

Local Opaque loopRun walkRest originalNames.
Lemma disjoint_reader_exit b p :
  RomNamesFits b ->
  (p = afterRomNamesCall b \/ p = W (b + 1763547) \/
   p = W (b + 1763554) \/ p = W (b + 1763538)) ->
  ~ InReader b p.
Proof.
  intros [Lo Hi] Cases.
  unfold afterRomNamesCall in Cases. rewrite intern_entry_address in Cases.
  destruct Cases as [-> | [-> | [-> | ->]]]; unfold InReader; rewrite U_W, Z.mod_small by lia; lia.
Qed.

Lemma first_names_outside b G input pins n z :
  RomNamesFits b -> FirstNamesExit b G input pins n z -> ~ InReader b (pc z).
Proof.
  intros Fits [_ _ _ Outcome]. apply (disjoint_reader_exit b (pc z) Fits).
  destruct Outcome as [[PC _]|[_ [[PC _]|[[PC _]|PC]]]].
  - left. exact PC.
  - right. left. exact PC.
  - right. right. left. exact PC.
  - right. right. right. exact PC.
Qed.

Definition FirstTraversalSuffix b G input pins n tail y last :=
  exists k z rest,
    drive numericExecute (104+k) n tail = Some (z,rest) /\
    drive numericExecute k y last = Some (z,rest) /\
    FirstNamesExit b G input pins n z /\
    NamesOutcome b G (machine n) (afterRomNamesCall b)
      (originalNames (Datatypes.S abiFuelM) (W 0) 51 1 (presized input pins))
      (walkRest (nstrPushed input pins)) z.

Lemma traversal_suffix b G input pins n tail y last steps z rest :
  InitialSource input pins -> RomNamesFits b ->
  ReaderLeg b 104 n tail y last ->
  drive numericExecute steps n tail = Some (z,rest) ->
  FirstNamesExit b G input pins n z ->
  FirstTraversalSuffix b G input pins n tail y last.
Proof.
  intros Source Fits Leg Drive Exit.
  destruct (reader_remainder b 104 n tail y last steps z rest Leg Drive
    (first_names_outside b G input pins n z Fits Exit)) as (k & Count & After).
  exists k,z,rest. split; [now rewrite <- Count|]. split; [exact After|].
  split; [exact Exit|].
  rewrite <- (first_walk input pins Source).
  exact (nx_result _ _ _ _ _ _ _ _ _ _ Exit).
Qed.

Lemma first_names_depth b G m n :
  AtRomNames b G m n -> U (regs (machine n) R14) < Z.of_nat (Datatypes.S abiFuelM).
Proof.
  intro At. rewrite (names_fuel _ _ _ _ At), Nat2Z.inj_succ, abi_fuel_binary.
  change (4611686018427366521 < 4611686018427387903). lia.
Qed.

Theorem mapped_first_traversal b d target base size ip pp sp input pins extra a p r i n :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  2633170 + b < wordModulus ->
  BytesAt (dmem d) (W (1500476+b)) checkerText ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  LayoutOk G -> InitialSource input pins ->
  ReadyAtNames b d G base size sp input pins a p r i n ->
  forall tail y last, ReaderLeg b 104 n tail y last ->
    FirstTraversalSuffix b G input pins n tail y last.
Proof.
  intros Inputs High Bytes Separate G Layout Source
    [_ [_ [At [_ [_ [Entry [_ [Keep _]]]]]]]] tail y last Leg.
  pose proof Inputs as [_ [_ [_ [_ [Fits _]]]]].
  pose proof (text_apart _ _ _ _ _ _ _ _ _ Separate) as Apart.
  pose proof (reader_image_apart b d target base size ip pp sp input pins extra
    Inputs Apart) as Safe.
  pose proof (entry_image (checkerImage b) base size ip _ pp _ sp d n
    (text_loaded _ _ _ Bytes) Apart Keep) as Image.
  assert (Count : Z.of_nat 51 < wordModulus) by (unfold wordModulus; lia).
  destruct (run_names_loop b G (Datatypes.S abiFuelM) (W 0) 51 1 (presized input pins)
    n (afterRomNamesCall b) (proj1 Fits) High Layout eq_refl Image Safe Count
    (first_names_depth _ _ _ _ At) Entry) as [bound Run].
  destruct (Run tail) as (steps & z & rest & _ & Drive & Exit).
  exact (traversal_suffix b G input pins n tail y last steps z rest
    Source Fits Leg Drive Exit).
Qed.
End X64FirstNumericTraversal.
