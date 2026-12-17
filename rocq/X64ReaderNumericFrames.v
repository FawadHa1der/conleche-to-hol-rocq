(** The live reader images come from the original entry memory. Carry
    the exact stack distance, fuel and frame facts from both tag calls
    to the first anonymous probe, including each pushed return address. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64SetupStoreBytes X64CheckModeFrame X64DriverCapReturn
  X64InternEntryBytes X64InternEntrySteps X64RomNamesBytes X64RomNamesHead
  X64RomNamesDispatch X64RomNameBytes X64RomNameHead X64RomNameDispatch
  X64FirstRomName X64InternNanonBytes X64InternNanonHead X64NanonFindBytes
  X64NanonFindHead X64NanonFindMiss X64DriverNanonFind X64DriverNanonMiss
  X64DriverRomBlock X64PresizeNumericFields X64ReaderNumericStep X64ReaderNumericBytes
  X64ReaderNumericCalls X64ProbeNumericBytes X64ProbeNumericCall X64ProbeNumericMiss
  AguaLPhysicalLayout AguaLAbiLayout AguaLCheckLoadedPresize
  AguaCheckerTable AguaCheckerInlinedData.
Import ListNotations X64Words X64 X64SetupStoreBytes X64CheckModeFrame X64DriverCapReturn
  X64InternEntryBytes X64InternEntrySteps X64RomNamesBytes X64RomNamesHead
  X64RomNamesDispatch X64RomNameBytes X64RomNameHead X64RomNameDispatch
  X64FirstRomName X64InternNanonBytes X64InternNanonHead X64NanonFindBytes
  X64NanonFindHead X64NanonFindMiss X64DriverNanonFind X64DriverNanonMiss
  X64DriverRomBlock X64PresizeNumericFields X64ReaderNumericStep X64ReaderNumericBytes
  X64ReaderNumericCalls X64ProbeNumericBytes X64ProbeNumericCall X64ProbeNumericMiss
  AguaLPhysicalLayout AguaLAbiLayout AguaLCheckLoadedPresize.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ReaderNumericFrames.
Local Opaque checkerTable presized AguaCheckerInlinedData0001.

Definition ReaderImages b G n :=
  RomNameOffStack b G /\ RomNameImage b (dmem (machine n)) /\
  InternNanonOffStack b G /\ InternNanonImage b (dmem (machine n)) /\
  NanonFindOffStack b G /\ NanonFindImage b (dmem (machine n)).

Lemma reader_images b d target base size ip pp sp input pins extra n :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  (forall q, CodeOutside base size sp q -> dmem (machine n) q = dmem d q) ->
  ReaderImages b (abiLayout checkerTable base ip (List.length input) pp (List.length pins)) n.
Proof.
  intros (Call & Size & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
    Reader & Place & Anon & AnonPlace & Find & FindPlace & _) Keep.
  split.
  - intros i I. exact (body_off_stack d target base size ip pp sp input pins _ Call Size (Place i I)).
  - split.
    + intros i v Cell. assert (I : (i < List.length (map B romNameBytes))%nat).
      { apply nth_error_Some. rewrite Cell. discriminate. }
      exact (eq_trans (Keep _ (Place i I)) (Reader i v Cell)).
    + split.
      * intros i I. exact (body_off_stack d target base size ip pp sp input pins _
          Call Size (AnonPlace i I)).
      * split.
        -- intros i v Cell. assert (I : (i < List.length (map B internNanonBytes))%nat).
           { apply nth_error_Some. rewrite Cell. discriminate. }
           exact (eq_trans (Keep _ (AnonPlace i I)) (Anon i v Cell)).
        -- split.
           ++ intros i I. exact (body_off_stack d target base size ip pp sp input pins _
                Call Size (FindPlace i I)).
           ++ intros i v Cell. assert (I : (i < List.length (map B nanonFindBytes))%nat).
              { apply nth_error_Some. rewrite Cell. discriminate. }
              exact (eq_trans (Keep _ (FindPlace i I)) (Find i v Cell)).
Qed.

Definition ReadParent b G m w h :=
  AtTagCall b G m (W 0) (afterRomNameCall b) (B 1) (machine w) h.
Definition ReadAnon b G m h t :=
  AtTagCall b G m (W 1) (afterParentCall b) (B 0) (machine h) t.
Definition ReadStart b G m v w :=
  AtRomName b G m (W 0) (W 51) (W 1) (afterRomNamesCall b) (machine v) w.

Lemma paired_tags b G input pins extra v w :
  LayoutOk G -> layoutTable G = checkerTable -> pins = AguaCheckerInlinedData0001 ++ extra ->
  ReaderImages b G v -> AtRomNames b G (presized input pins) v ->
  ReadStart b G (presized input pins) v w ->
  RomNamePath b 19 (ReadParent b G (presized input pins) w) w /\
  (forall h, ReadParent b G (presized input pins) w h ->
    RomNamePath b 17 (ReadAnon b G (presized input pins) h) h).
Proof.
  intros Layout Table Match [Off [Image _]] Caller Reader.
  destruct (first_reader_context b G _ v w Caller Reader Off Image) as [Entry [Space Fuel]].
  destruct (first_tags input pins extra Match) as [First Second].
  split.
  - exact (paired_rom_name_valid b G (presized input pins) (W 0) (afterRomNameCall b) w (B 1)
      Layout Table Off Entry First ltac:(lia)).
  - intros h Parent.
    pose proof (tc_distance _ _ _ _ _ _ _ _ Parent) as SP.
    pose proof (tc_fuel _ _ _ _ _ _ _ _ Parent) as Left.
    assert (Next : RomNameEntry b G (presized input pins) (W 1) (afterParentCall b) h).
    { exact (recursive_parent b G _ (W 0) (afterRomNameCall b) (B 1) (machine w) h
        Parent ltac:(change (1 <> 0); lia) ltac:(lia)). }
    exact (paired_rom_name_valid b G (presized input pins) (W 1) (afterParentCall b) h (B 0)
      Layout Table Off Next Second ltac:(lia)).
Qed.

Lemma paired_first_find b G m v w h t :
  LayoutOk G -> ReaderImages b G v -> AtRomNames b G m v ->
  ReadStart b G m v w -> ReadParent b G m w h -> ReadAnon b G m h t ->
  InternNanonPath b 12 (fun x =>
    AtFirstFind b G m (machine t) x /\ NanonFindImage b (dmem (machine x))) t.
Proof.
  intros Layout [_ [_ [Apart [Image [Safe Code]]]]] Names Reader Parent Anon.
  pose proof (names_distance _ _ _ _ Names) as D1.
  pose proof (names_fuel _ _ _ _ Names) as F1.
  pose proof (reader_distance _ _ _ _ _ _ _ _ _ Reader) as D2.
  pose proof (reader_fuel _ _ _ _ _ _ _ _ _ Reader) as F2.
  pose proof (tc_distance _ _ _ _ _ _ _ _ Parent) as D3.
  pose proof (tc_fuel _ _ _ _ _ _ _ _ Parent) as F3.
  pose proof (tc_distance _ _ _ _ _ _ _ _ Anon) as D4.
  pose proof (tc_fuel _ _ _ _ _ _ _ _ Anon) as F4.
  assert (Kept : forall q, ~ InStack G (Z.to_nat (U q)) ->
      dmem (machine t) q = dmem (machine v) q).
  { intros q Out.
    rewrite (tc_keep _ _ _ _ _ _ _ _ Anon q (or_introl Out)),
      (tc_keep _ _ _ _ _ _ _ _ Parent q (or_introl Out)).
    exact (reader_keep _ _ _ _ _ _ _ _ _ Reader q (or_introl Out)). }
  assert (Bytes : InternNanonImage b (dmem (machine t))).
  { intros i value Cell.
    assert (I : (i < List.length (map B internNanonBytes))%nat).
    { apply nth_error_Some. rewrite Cell. discriminate. }
    exact (eq_trans (Kept _ (Apart i I)) (Image i value Cell)). }
  pose proof (first_nanon_entry b G m _ _ _ t Anon ltac:(lia) Bytes) as Entry.
  refine (reader_post (internNanonTick b) b 12 _ _ t _
    (paired_intern_nanon_find b G m _ t Layout Apart Entry ltac:(lia))).
  intros x Find.
  assert (At : AtFirstFind b G m (machine t) x).
  { pose proof (find_distance _ _ _ _ _ _ Find) as D5.
    pose proof (find_fuel _ _ _ _ _ _ Find) as F5.
    split; [exact Find|]. split; lia. }
  split; [exact At|].
  intros i z Cell.
  assert (I : (i < List.length (map B nanonFindBytes))%nat).
  { apply nth_error_Some. rewrite Cell. discriminate. }
  pose proof (Safe i I) as Out.
  exact (eq_trans (find_keep _ _ _ _ _ _ Find _ (or_introl Out))
    (eq_trans (Kept _ Out) (Code i z Cell))).
Qed.

Lemma paired_first_miss b G input pins v t x :
  LayoutOk G -> layoutTable G = checkerTable -> ReaderImages b G v ->
  AtFirstFind b G (presized input pins) (machine t) x ->
  NanonFindImage b (dmem (machine x)) ->
  NanonFindPath b 42 (FirstMiss b G (presized input pins) x) x.
Proof.
  intros Layout Table [_ [_ [Apart [_ [Safe _]]]]] At Image.
  refine (reader_post (nanonFindTick b) b 42 _ _ x _
    (paired_nanon_find_miss b G input pins (afterAnonCall b) (machine t) x
      Layout Table (proj1 At) Image Safe)).
  intros y Miss. exact (first_miss b G input pins (machine t) x y Layout Apart Safe At Image Miss).
Qed.
End X64ReaderNumericFrames.
