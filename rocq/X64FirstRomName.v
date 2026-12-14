(** Matching pins force the first two generated ROM reads to select
    the parent branch and the anonymous branch respectively. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Frames X64SetupStoreBytes
  X64InternEntryBytes X64InternEntrySteps X64RomNamesBytes X64RomNamesHead
  X64RomNamesDispatch X64RomNameBytes X64RomNameHead X64RomNameTag X64RomNameDispatch
  AguaL AguaLAbiInitialHeap AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLCheckLoadedPresize AguaLCheckLoadedReader AguaCheckerTable
  AguaCheckerInlinedData.
Import ListNotations X64Words X64 X64Memory X64Frames X64SetupStoreBytes
  X64InternEntryBytes X64InternEntrySteps X64RomNamesBytes X64RomNamesHead
  X64RomNamesDispatch X64RomNameBytes X64RomNameHead X64RomNameTag X64RomNameDispatch
  AguaLAbiInitialHeap AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLCheckLoadedPresize AguaLCheckLoadedReader.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64FirstRomName.
Local Opaque checkerTable presized AguaCheckerInlinedData0001.

Lemma first_tags input pins extra :
  pins = AguaCheckerInlinedData0001 ++ extra ->
  tagAt (presized input pins) (W 0) = Some (B 1) /\
  tagAt (presized input pins) (W 1) = Some (B 0).
Proof.
  intro Match. unfold tagAt, pinsArray. rewrite presized_pins, Match.
  destruct pin_prefix as [rest Prefix]. rewrite Prefix. split; reflexivity.
Qed.

Lemma first_reader_context b G m v s :
  AtRomNames b G m v ->
  AtRomName b G m (W 0) (W 51) (W 1) (afterRomNamesCall b) (machine v) s ->
  RomNameOffStack b G -> RomNameImage b (dmem (machine v)) ->
  RomNameEntry b G m (W 0) (afterRomNameCall b) s /\
  U (regs (machine s) RSP) - Z.of_nat (stackLow G) = 1073741656 /\
  U (regs (machine s) R14) = 4611686018427366520.
Proof.
  intros Caller Reader Safe Bytes.
  destruct Reader as [At Memory Bounds SP Distance Table Fuel Cursor Ret C N Base CallerRet Vec Kept Code].
  pose proof (names_distance _ _ _ _ Caller) as Previous.
  pose proof (names_fuel _ _ _ _ Caller) as Counter.
  split; [|split;lia].
  constructor; try assumption.
  - lia.
  - intros i x Cell.
    assert (I : (i < List.length (map B romNameBytes))%nat).
    { apply nth_error_Some. rewrite Cell. discriminate. }
    exact (eq_trans (Kept _ (or_introl (Safe i I))) (Bytes i x Cell)).
Qed.

Lemma names_post_mono b n (P Q : state -> Prop) s :
  (forall t, P t -> Q t) -> romNamesRun b n P s -> romNamesRun b n Q s.
Proof.
  intros Next. revert s. induction n as [|n IH]; intros s Run.
  - apply Next. exact Run.
  - cbn [romNamesRun] in Run |- *. eapply All_mono; [exact IH|exact Run].
Qed.

Definition ReachesAnonymous b G m s :=
  romNameRun b 36 (fun t => exists u,
    AtTagCall b G m (W 0) (afterRomNameCall b) (B 1) (machine s) u /\
    AtTagCall b G m (W 1) (afterParentCall b) (B 0) (machine u) t) s.

Local Opaque romNameRun.
Theorem first_reader_through_anon b G input pins extra v s :
  LayoutOk G -> layoutTable G = checkerTable ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  AtRomNames b G (presized input pins) v ->
  AtRomName b G (presized input pins) (W 0) (W 51) (W 1)
    (afterRomNamesCall b) (machine v) s ->
  RomNameOffStack b G -> RomNameImage b (dmem (machine v)) ->
  ReachesAnonymous b G (presized input pins) s.
Proof.
  intros Layout Table Match Caller Reader Off Image.
  destruct (first_reader_context b G _ v s Caller Reader Off Image) as [Entry [Distance Counter]].
  destruct (first_tags input pins extra Match) as [First Second].
  exact (rom_name_two_calls b G (presized input pins) s Layout Table Off Entry
    ltac:(lia) ltac:(lia) First Second).
Qed.

End X64FirstRomName.
Print Assumptions X64FirstRomName.first_reader_context.
Print Assumptions X64FirstRomName.first_reader_through_anon.
