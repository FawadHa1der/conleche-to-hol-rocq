(** A single chosen stream through both tag calls and the anonymous
    lookup. The local drives and the numeric drives share every boundary,
    including the state at the recursive parent CALL. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64SetupStoreBytes X64CheckModeFrame X64DriverCapReturn
  X64InternEntryBytes X64InternEntrySteps X64RomNamesBytes X64RomNamesHead
  X64RomNamesDispatch X64RomNameBytes X64RomNameHead X64RomNameDispatch
  X64FirstRomName X64InternNanonBytes X64InternNanonHead X64NanonFindBytes
  X64NanonFindHead X64NanonFindMiss X64DriverNanonFind X64DriverNanonMiss
  X64DriverRomBlock X64PresizeNumericFields X64ReaderNumericStep X64ReaderNumericBytes
  X64ReaderNumericCalls X64ProbeNumericBytes X64ProbeNumericCall X64ProbeNumericMiss
  AguaLPhysicalLayout AguaLAbiLayout AguaLCheckLoadedPresize
  X64RomPairFrame X64CheckAOuter X64ReaderNumericFrames X64DriverNumericPresize X64ReaderNumericCut
  X64ExecutionBound X64NumericExecution X64MainMoves X64MatchedSegment
  AguaCheckerTable AguaCheckerInlinedData.
Import ListNotations X64Words X64 X64SetupStoreBytes X64CheckModeFrame X64DriverCapReturn
  X64InternEntryBytes X64InternEntrySteps X64RomNamesBytes X64RomNamesHead
  X64RomNamesDispatch X64RomNameBytes X64RomNameHead X64RomNameDispatch
  X64FirstRomName X64InternNanonBytes X64InternNanonHead X64NanonFindBytes
  X64NanonFindHead X64NanonFindMiss X64DriverNanonFind X64DriverNanonMiss
  X64DriverRomBlock X64PresizeNumericFields X64ReaderNumericStep X64ReaderNumericBytes
  X64ReaderNumericCalls X64ProbeNumericBytes X64ProbeNumericCall X64ProbeNumericMiss
  AguaLPhysicalLayout AguaLAbiLayout AguaLCheckLoadedPresize
  X64RomPairFrame X64CheckAOuter X64ReaderNumericFrames X64DriverNumericPresize X64ReaderNumericCut
  X64ExecutionBound X64NumericExecution X64MainMoves X64MatchedSegment.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ReaderNumericTrace.
Local Opaque checkerTable AguaCheckerInlinedData0001 presized drive numericExecute
  romNamesRun romNameRun internNanonRun nanonFindRun.

Record MissTrace b G input pins n tail w h t x y last : Prop := {
  mt_leg : ReaderLeg b 104 n tail y last;
  mt_calls : exists a c e f,
    ReaderMove (romNamesTick b) 14 n tail w a /\
    ReaderMove (romNameTick b) 19 w a h c /\
    ReaderMove (romNameTick b) 17 h c t e /\
    ReaderMove (internNanonTick b) 12 t e x f /\
    ReaderMove (nanonFindTick b) 42 x f y last;
  mt_start : ReadStart b G (presized input pins) n w;
  mt_parent : ReadParent b G (presized input pins) w h;
  mt_anon : ReadAnon b G (presized input pins) h t;
  mt_lookup : AtFirstFind b G (presized input pins) (machine t) x;
  mt_miss : FirstMiss b G (presized input pins) x y
}.

(** Each PUSH in the prefix extends the stack downwards. All older
    bytes at and above the traversal's entry RSP therefore survive the
    intervening calls and the lookup RET. *)
Definition RetainedCaller b G n y :=
  NamesKept G (machine n) (machine y) /\ Slots b G (machine y).

Lemma names_kept_down G a d t :
  U (regs d RSP) <= U (regs a RSP) ->
  NamesKept G a d -> NamesKept G d t -> NamesKept G a t.
Proof.
  intros Down First Second q Safe.
  transitivity (dmem d q); [|exact (First q Safe)].
  apply Second. destruct Safe as [Off|Above]; [left; exact Off|right; lia].
Qed.

Lemma miss_kept b G input pins n tail w h t x y last :
  MissTrace b G input pins n tail w h t x y last ->
  NamesKept G (machine n) (machine y).
Proof.
  intros [_ _ Read Parent Anon [Find _] Miss].
  pose proof (reader_distance _ _ _ _ _ _ _ _ _ Read) as D1.
  pose proof (tc_distance _ _ _ _ _ _ _ _ Parent) as D2.
  pose proof (tc_distance _ _ _ _ _ _ _ _ Anon) as D3.
  pose proof (find_distance _ _ _ _ _ _ Find) as D4.
  refine (names_kept_down G (machine n) (machine w) (machine y) ltac:(lia)
    (reader_keep _ _ _ _ _ _ _ _ _ Read) _).
  refine (names_kept_down G (machine w) (machine h) (machine y) ltac:(lia)
    (tc_keep _ _ _ _ _ _ _ _ Parent) _).
  refine (names_kept_down G (machine h) (machine t) (machine y) ltac:(lia)
    (tc_keep _ _ _ _ _ _ _ _ Anon) _).
  exact (names_kept_down G (machine t) (machine x) (machine y) ltac:(lia)
    (find_keep _ _ _ _ _ _ Find) (miss_keep _ _ _ _ _ (first_return _ _ _ _ _ Miss))).
Qed.

Lemma retain_caller b G input pins n tail w h t x y last :
  LayoutOk G -> StackSize G -> AtRomNames b G (presized input pins) n ->
  Slots b G (machine n) -> MissTrace b G input pins n tail w h t x y last ->
  RetainedCaller b G n y.
Proof.
  intros Layout Size Entry Saved Trace.
  pose proof (miss_kept _ _ _ _ _ _ _ _ _ _ _ _ Trace) as Keep.
  split; [exact Keep|].
  refine (X64CheckAOuter.bytes b G (machine n) (machine y) Layout Size Saved _).
  intros q _ Above. apply Keep. right.
  pose proof (names_distance _ _ _ _ Entry). lia.
Qed.

Theorem first_miss_trace b G input pins extra n tail :
  RomNamesFits b -> LayoutOk G -> layoutTable G = checkerTable ->
  pins = AguaCheckerInlinedData0001 ++ extra ->
  AtRomNames b G (presized input pins) n ->
  RomNamesEntry b G (presized input pins) (W 0) (W 51) (W 1) (afterRomNamesCall b) n ->
  RomNamesOffStack b G -> ReaderImages b G n ->
  exists w h t x y last, MissTrace b G input pins n tail w h t x y last.
Proof.
  intros Fits Layout Table Match At Entry Apart Images.
  pose proof (paired_names_first b G _ n Layout Apart At Entry) as Start.
  destruct (reader_take (romNamesTick b) b 14 _ n tail Fits Start)
    as (w & a & L1 & M1 & Read).
  destruct (paired_tags b G input pins extra n w Layout Table Match Images At Read)
    as [First Second].
  destruct (reader_take (romNameTick b) b 19 _ w a Fits First)
    as (h & c & L2 & M2 & Parent).
  destruct (reader_take (romNameTick b) b 17 _ h c Fits (Second h Parent))
    as (t & e & L3 & M3 & Anon).
  pose proof (paired_first_find b G _ n w h t Layout Images At Read Parent Anon) as Lookup.
  destruct (reader_take (internNanonTick b) b 12 _ t e Fits Lookup)
    as (x & f & L4 & M4 & Find & Image).
  pose proof (paired_first_miss b G input pins n t x Layout Table Images Find Image) as Probe.
  destruct (reader_take (nanonFindTick b) b 42 _ x f Fits Probe)
    as (y & last & L5 & M5 & Miss).
  exists w,h,t,x,y,last.
  constructor; [| |exact Read|exact Parent|exact Anon|exact Find|exact Miss].
  - pose proof (reader_append b 14 19 n tail w a h c L1 L2) as A.
    pose proof (reader_append b 33 17 n tail h c t e A L3) as B.
    pose proof (reader_append b 50 12 n tail t e x f B L4) as C.
    exact (reader_append b 62 42 n tail x f y last C L5).
  - exists a,c,e,f. exact (conj M1 (conj M2 (conj M3 (conj M4 M5)))).
Qed.

(** Take the original local continuation on the very same calls. Its
    existential parent witness is unnecessary, since mt_parent above
    refers to the actual intermediate state after nineteen steps. *)
Lemma continue_first_miss b d G base size sp input pins Q initial i n tail w h t x y last :
  FromFirstNames b d G base size sp input pins Q initial i n ->
  MissTrace b G input pins n tail w h t x y last ->
  (forall q, CodeOutside base size sp q -> dmem (machine y) q = dmem d q) /\ Q y.
Proof.
  intros [_ [_ [_ [_ [_ Start]]]]] [_ Moves _ _ _ _ _].
  destruct Moves as (a & c & e & f & [_ N] & [_ P] & [_ A] & [_ I] & [_ F]).
  destruct (rom_names_post_bits b 14 _ n Start tail w a N) as [_ Tags].
  unfold ToFirstFind in Tags.
  pose proof (drive_more (romNameTick b) 19 17 w a h c t e P A) as Both.
  destruct (rom_name_post_bits b 36 _ w Tags a t e Both) as (u & _ & _ & Probe).
  destruct (intern_nanon_post_bits b 12 _ t Probe e x f I) as [_ Find].
  exact (proj2 (nanon_find_post_bits b 42 _ x Find f y last F)).
Qed.

Definition missCount input pins := (namesCount input pins + 104)%nat.

Local Opaque namesCount.
Lemma miss_count input pins : 375532 <= Z.of_nat (missCount input pins) <= 375628.
Proof.
  unfold missCount. rewrite Nat2Z.inj_add. pose proof (names_count input pins). lia.
Qed.

Definition SplitAtMiss b d target bits steps terminal rest input pins y last :=
  Point b target (State d (W (1675062+b))) bits steps terminal rest
    (missCount input pins) y last.

Local Opaque FromFirstNames.
Theorem reader_first_miss b d target base size ip pp sp input pins extra Q
    bits steps terminal rest more a p r tail i n :
  ReaderInputs b d target base size ip pp sp input pins extra -> pc terminal = target ->
  SplitAtNames b d target bits steps terminal rest input pins more p r tail i n ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  LayoutOk G ->
  ReadyAtNames b d G base size sp input pins a p r i n ->
  FromFirstNames b d G base size sp input pins Q a i n ->
  exists w h t x y last,
    MissTrace b G input pins n tail w h t x y last /\
    SplitAtMiss b d target bits steps terminal rest input pins y last /\
    RetainedCaller b G n y /\
    (forall q, CodeOutside base size sp q -> dmem (machine y) q = dmem d q) /\ Q y.
Proof.
  intros Inputs PC [_ [_ [Previous _]]] G Layout
    [_ [_ [At [_ [Saved [Entry [Apart [Keep _]]]]]]]] Reader.
  pose proof Inputs as (_ & _ & _ & _ & Fits & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Match & _).
  pose proof (reader_images b d target base size ip pp sp input pins extra n Inputs Keep) as Images.
  destruct (first_miss_trace b G input pins extra n tail Fits Layout eq_refl Match
    At Entry Apart Images) as (w & h & t & x & y & last & Trace).
  exists w,h,t,x,y,last. split; [exact Trace|]. split.
  - exact (reader_point _ _ _ _ _ _ _ _ _ _ _ _ _ PC Previous
      (mt_leg _ _ _ _ _ _ _ _ _ _ _ _ Trace)).
  - split.
    + exact (retain_caller b G input pins n tail w h t x y last Layout
        (abi_stack_size checkerTable base ip (List.length input) pp (List.length pins))
        At Saved Trace).
    + exact (continue_first_miss b d G base size sp input pins Q a i n tail w h t x y last
        Reader Trace).
Qed.
End X64ReaderNumericTrace.
