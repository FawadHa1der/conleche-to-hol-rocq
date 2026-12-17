(** Combine the two properties on the same quantified effect tree.
    Use determinism at the common push to identify preserved bytes
    through the existential caller states of the later trace. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare
  X64PresizeRun X64InternCallBytes X64InternEntryBytes X64InternEntrySteps
  X64RomNamesBytes X64RomNamesHead X64RomNamesDispatch X64RomNameBytes X64RomNameDispatch
  X64FirstRomName X64InternNanonBytes X64InternNanonHead X64NanonFindMiss
  X64NanonPersistentCall X64RomChildFrame X64DriverPresize X64DriverInternCall
  X64DriverRomNames X64DriverNanonFind X64DriverNanonMiss X64DriverNanonPush
  X64DriverRomChild X64DriverRomStringCall X64RomEqOrigin X64RomPairFrame X64RomReturnStart X64RomReturnOrigin
  X64CheckAOuter X64CheckAPresize
  AguaLPhysicalLayout AguaLStackFrames AguaLCheckLoadedPresize AguaCheckerTable.
Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare
  X64PresizeRun X64InternCallBytes X64InternEntryBytes X64InternEntrySteps
  X64RomNamesBytes X64RomNamesHead X64RomNamesDispatch X64RomNameBytes X64RomNameDispatch
  X64FirstRomName X64InternNanonBytes X64InternNanonHead X64NanonFindMiss
  X64NanonPersistentCall X64RomChildFrame X64DriverPresize X64DriverInternCall
  X64DriverRomNames X64DriverNanonFind X64DriverNanonMiss X64DriverNanonPush
  X64DriverRomChild X64DriverRomStringCall X64RomEqOrigin X64RomPairFrame X64RomReturnStart X64RomReturnOrigin
  X64CheckAOuter X64CheckAPresize
  AguaLPhysicalLayout AguaLStackFrames AguaLCheckLoadedPresize.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64CheckAOrigin.
Local Opaque load checkerTable presized ReachesPresize.

Lemma outer_reader b G m origin u initial w :
  LayoutOk G -> StackSize G ->
  AtIntern b G m origin u ->
  U (regs (machine u) RSP) - Z.of_nat (stackLow G) = 1073741752 ->
  AtRomNames b G m initial -> CallerKept (dmem (machine u)) initial ->
  AtRomName b G m (W 0) (W 51) (W 1) (afterRomNamesCall b) (machine initial) w ->
  Slots b G (machine u) -> Slots b G (machine w).
Proof.
  intros Layout Size At Dist Names Kept Reader Old.
  refine (bytes b G (machine u) (machine w) Layout Size
    Old _).
  intros q _ Above.
  pose proof (names_distance _ _ _ _ Names) as Space.
  transitivity (dmem (machine initial) q).
  - apply (reader_keep _ _ _ _ _ _ _ _ _ Reader). right. lia.
  - apply Kept. lia.
Qed.

Definition OuterAtMiss b G input pins y :=
  let m := presized input pins in
  exists initial w r t x,
    AtRomNames b G m initial /\
    AtRomName b G m (W 0) (W 51) (W 1) (afterRomNamesCall b) (machine initial) w /\
    AtTagCall b G m (W 0) (afterRomNameCall b) (B 1) (machine w) r /\
    Recursion b G input pins r t /\
    AtFirstFind b G m (machine t) x /\ FirstMiss b G m x y /\
    ReturnWord b G (machine w) /\ Slots b G (machine w).

Lemma saved_return b G input pins y :
  OuterAtMiss b G input pins y -> SavedAtMiss b G input pins y.
Proof.
  intros (initial & w & r & t & x & A & B0 & C & D & E & F & Old & _).
  exists initial,w,r,t,x. exact (conj A (conj B0 (conj C (conj D (conj E (conj F Old)))))).
Qed.

Theorem keep_slots b d G base size sp input pins (P : state -> Prop) :
  LayoutOk G -> StackSize G -> HeaderSizes G -> ReachesPresize b d (PresizeDistance G) ->
  ReachesPresize b d (fun _ s => Slots b G (machine s)) ->
  ThroughMiss b d G base size sp input pins P ->
  ThroughMiss b d G base size sp input pins (fun y => OuterAtMiss b G input pins y /\ P y).
Proof.
  unfold ThroughMiss, ThroughFind. intros Layout Size Headers Measure Extra Run.
  assert (Both : ReachesPresize b d (fun a s => PresizeDistance G a s /\ Slots b G (machine s))).
  { eapply reaches_both; [|exact Measure|exact Extra]. intros a s D S. exact (conj D S). }
  eapply reaches_both; [|exact Both|exact Run].
  intros initial s [Distance Old] [Source [Traversal BodyRun]]. split; [exact Source|].
  split; [exact Traversal|].
  eapply total_post; [|exact BodyRun].
  intros start [Post Invoke]. split; [exact Post|].
  eapply intern_post; [|exact Invoke].
  intros u [At [Frame Step]]. split; [exact At|]. split; [exact Frame|].
  assert (Dist : U (regs (machine u) RSP) - Z.of_nat (stackLow G) = 1073741752).
  { rewrite (intern_exact _ _ _ _ _ At), intern_state_stack.
    unfold callSP. rewrite (result_sp _ _ _ _ _ Post), add_sub_restore. exact Distance. }
  destruct (X64CheckAPresize.after_presize _ _ _ _ _ Layout Size Headers Old Distance Post)
    as [AtCall CallSpace].
  pose proof (X64CheckAPresize.after_intern _ _ _ _ _ Layout Size AtCall CallSpace At) as Pushed.
  eapply intern_entry_post; [|exact Step].
  intros v [Ready [Saved [Kept Reader]]]. split; [exact Ready|].
  split; [exact Saved|]. split; [exact Kept|].
  eapply names_post_mono; [|exact Reader].
  intros w [Entered Read]. split; [exact Entered|].
  pose proof (through_reader _ _ _ _ _ _ _ Layout Size At Dist Ready Saved Entered) as Return.
  pose proof (outer_reader _ _ _ _ _ _ _ Layout Size At Dist Ready Saved Entered Pushed) as Passed.
  unfold ToFirstFind in Read |- *. eapply rom_name_post; [|exact Read].
  intros t [r [Parent [Anon Find]]]. exists r. split; [exact Parent|]. split; [exact Anon|].
  eapply intern_nanon_post; [|exact Find]. intros x [AtX Lookup]. split; [exact AtX|].
  eapply nanon_find_post_map; [|exact Lookup]. intros y [Miss [Same Result]].
  split; [exact Miss|]. split; [exact Same|]. split; [|exact Result].
  exists v,w,r,t,x.
  exact (conj Ready (conj Entered (conj Parent (conj Anon (conj AtX (conj Miss (conj Return Passed))))))).
Qed.

(** Compare the two existential reader origins at the common push
    endpoint on the exact same bits. No equality of origins is assumed. *)
Lemma suffix_outer b G input pins w r t y bits v rest :
  LayoutOk G -> StackSize G -> layoutTable G = checkerTable -> InternNanonFits b ->
  InternNanonOffStack b G -> OuterAtMiss b G input pins y ->
  NumericStringCall b G input pins w r t y bits v rest ->
  Slots b G (machine w).
Proof.
  intros Layout Size Table Fits Off (initial & w0 & r0 & t0 & x &
    Names & Reader & Outer & Inner & Find & Miss & _ & Old) Call.
  destruct (miss_to_push b G input pins (machine t0) x y Layout Table Fits Off Find Miss bits)
    as [z [next [Head [Entry _]]]].
  destruct (push_path _ _ _ _ _ _ _ _ _ _ _ Call) as [z1 [next1 [Other Path]]].
  rewrite Head in Other. injection Other as Same _. subst z1.
  destruct (path_keeps b G input pins w0 r0 t0 z (conj Outer (conj Inner Entry)))
    as [Dist0 Keep0].
  destruct (path_keeps b G input pins w r t z Path) as [Dist Keep].
  pose proof (reader_distance _ _ _ _ _ _ _ _ _ Reader) as Offset.
  pose proof (names_distance _ _ _ _ Names) as Distance.
  refine (bytes b G (machine w0) (machine w) Layout Size Old _).
  intros q _ Above.
  transitivity (dmem (machine z) q).
  - symmetry. apply Keep. right. lia.
  - apply Keep0. right. lia.
Qed.
End X64CheckAOrigin.
