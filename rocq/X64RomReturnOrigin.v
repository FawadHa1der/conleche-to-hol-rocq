(** The reserved-pins caller's own return word lies 72 bytes below
    stackHigh. This is distinct from the return PC of rom_names_to.
    Recover the absolute byte range before any of the nested calls. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare
  X64PresizeRun X64InternCallBytes X64InternEntryBytes X64InternEntrySteps
  X64RomNamesBytes X64RomNamesHead X64RomNamesDispatch X64RomNameBytes X64RomNameDispatch
  X64FirstRomName X64InternNanonBytes X64InternNanonHead X64NanonFindMiss
  X64NanonPersistentCall X64RomChildFrame X64DriverPresize X64DriverInternCall
  X64DriverRomNames X64DriverNanonFind X64DriverNanonMiss X64DriverNanonPush
  X64DriverRomChild X64DriverRomStringCall X64RomEqOrigin X64RomPairFrame X64RomReturnStart
  AguaLPhysicalLayout AguaLStackFrames AguaLCheckLoadedPresize AguaCheckerTable.
Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare
  X64PresizeRun X64InternCallBytes X64InternEntryBytes X64InternEntrySteps
  X64RomNamesBytes X64RomNamesHead X64RomNamesDispatch X64RomNameBytes X64RomNameDispatch
  X64FirstRomName X64InternNanonBytes X64InternNanonHead X64NanonFindMiss
  X64NanonPersistentCall X64RomChildFrame X64DriverPresize X64DriverInternCall
  X64DriverRomNames X64DriverNanonFind X64DriverNanonMiss X64DriverNanonPush
  X64DriverRomChild X64DriverRomStringCall X64RomEqOrigin X64RomPairFrame X64RomReturnStart
  AguaLPhysicalLayout AguaLStackFrames AguaLCheckLoadedPresize.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomReturnOrigin.
Local Opaque load checkerTable presized ReachesPresize.

Definition wordAddress G := W (Z.of_nat (stackLow G) + 1073741752).
Definition ReturnWord b G d :=
  load 8 (dmem d) (wordAddress G) = Some (U (afterInternCall b)).

Lemma saved_pc_address b :
  0 <= b -> 2633170 + b < wordModulus ->
  U (afterInternCall b) = b + 1844646.
Proof.
  intros Low High. unfold afterInternCall. rewrite intern_address, U_W.
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma at_intern_word b G m origin s :
  AtIntern b G m origin s ->
  U (regs (machine s) RSP) - Z.of_nat (stackLow G) = 1073741752 ->
  ReturnWord b G (machine s).
Proof.
  intros At Dist.
  assert (Address : wordAddress G = regs (machine s) RSP).
  { unfold wordAddress. rewrite <- (W_U (regs (machine s) RSP)). f_equal. lia. }
  unfold ReturnWord. rewrite Address. exact (intern_return _ _ _ _ _ At).
Qed.

Lemma word_bytes b G d t :
  LayoutOk G -> StackSize G -> ReturnWord b G d ->
  (forall q, InStack G (Z.to_nat (U q)) ->
     Z.of_nat (stackLow G) + 1073741752 <= U q -> dmem t q = dmem d q) ->
  ReturnWord b G t.
Proof.
  intros Layout Size Old Keep.
  unfold ReturnWord in *. rewrite <- Old. apply load_ext.
  intros i I. pose proof (layout_stack_end Layout) as EndStack.
  unfold StackSize in Size.
  assert (Location : U (offset (wordAddress G) i) =
    Z.of_nat (stackLow G) + 1073741752 + Z.of_nat i).
  { unfold offset, wordAddress. rewrite !U_W.
    rewrite (Z.mod_small (Z.of_nat (stackLow G) + 1073741752)) by lia.
    apply Z.mod_small. lia. }
  apply Keep; [unfold InStack|]; lia.
Qed.

Lemma as_name_return b G d :
  U (regs d RSP) - Z.of_nat (stackLow G) = 1073741704 ->
  ReturnWord b G d -> NameSlot d 6 (afterInternCall b).
Proof.
  intros Dist Old.
  assert (A : offset (regs d RSP) (8*6) = wordAddress G).
  { unfold offset, wordAddress. f_equal. lia. }
  unfold NameSlot. rewrite A. exact Old.
Qed.

Lemma through_reader b G m origin u initial w :
  LayoutOk G -> StackSize G ->
  AtIntern b G m origin u ->
  U (regs (machine u) RSP) - Z.of_nat (stackLow G) = 1073741752 ->
  AtRomNames b G m initial -> CallerKept (dmem (machine u)) initial ->
  AtRomName b G m (W 0) (W 51) (W 1) (afterRomNamesCall b) (machine initial) w ->
  ReturnWord b G (machine w).
Proof.
  intros Layout Size At Dist Names Kept Reader.
  refine (word_bytes b G (machine u) (machine w) Layout Size
    (at_intern_word _ _ _ _ _ At Dist) _).
  intros q _ Above.
  pose proof (names_distance _ _ _ _ Names) as Space.
  transitivity (dmem (machine initial) q).
  - apply (reader_keep _ _ _ _ _ _ _ _ _ Reader). right. lia.
  - apply Kept. lia.
Qed.

Definition SavedAtMiss b G input pins y :=
  let m := presized input pins in
  exists initial w r t x,
    AtRomNames b G m initial /\
    AtRomName b G m (W 0) (W 51) (W 1) (afterRomNamesCall b) (machine initial) w /\
    AtTagCall b G m (W 0) (afterRomNameCall b) (B 1) (machine w) r /\
    Recursion b G input pins r t /\
    AtFirstFind b G m (machine t) x /\ FirstMiss b G m x y /\
    ReturnWord b G (machine w).

Lemma saved_origin b G input pins y :
  SavedAtMiss b G input pins y -> OriginAtMiss b G input pins y.
Proof.
  intros (initial & w & r & t & x & A & B0 & C & D & E & F & _).
  exists initial,w,r,t,x. exact (conj A (conj B0 (conj C (conj D (conj E F))))).
Qed.

Theorem keep_return b d G base size sp input pins (P : state -> Prop) :
  LayoutOk G -> StackSize G -> ReachesPresize b d (PresizeDistance G) ->
  ThroughMiss b d G base size sp input pins P ->
  ThroughMiss b d G base size sp input pins (fun y => SavedAtMiss b G input pins y /\ P y).
Proof.
  unfold ThroughMiss, ThroughFind. intros Layout Size Measure Run.
  eapply reaches_both; [|exact Measure|exact Run].
  intros initial s Distance [Source [Traversal BodyRun]]. split; [exact Source|].
  split; [exact Traversal|].
  eapply total_post; [|exact BodyRun].
  intros start [Post Invoke]. split; [exact Post|].
  eapply intern_post; [|exact Invoke].
  intros u [At [Frame Step]]. split; [exact At|]. split; [exact Frame|].
  assert (Dist : U (regs (machine u) RSP) - Z.of_nat (stackLow G) = 1073741752).
  { rewrite (intern_exact _ _ _ _ _ At), intern_state_stack.
    unfold callSP. rewrite (result_sp _ _ _ _ _ Post), add_sub_restore. exact Distance. }
  eapply intern_entry_post; [|exact Step].
  intros v [Ready [Saved [Kept Reader]]]. split; [exact Ready|].
  split; [exact Saved|]. split; [exact Kept|].
  eapply names_post_mono; [|exact Reader].
  intros w [Entered Read]. split; [exact Entered|].
  pose proof (through_reader _ _ _ _ _ _ _ Layout Size At Dist Ready Saved Entered) as Return.
  unfold ToFirstFind in Read |- *. eapply rom_name_post; [|exact Read].
  intros t [r [Parent [Anon Find]]]. exists r. split; [exact Parent|]. split; [exact Anon|].
  eapply intern_nanon_post; [|exact Find]. intros x [AtX Lookup]. split; [exact AtX|].
  eapply nanon_find_post_map; [|exact Lookup]. intros y [Miss [Same Result]].
  split; [exact Miss|]. split; [exact Same|]. split; [|exact Result].
  exists v,w,r,t,x.
  exact (conj Ready (conj Entered (conj Parent (conj Anon (conj AtX (conj Miss Return)))))).
Qed.

(** Compare the two existential reader origins at the common push
    endpoint on the exact same bits. No equality of origins is assumed. *)
Lemma suffix_return b G input pins w r t y bits v rest :
  LayoutOk G -> StackSize G -> layoutTable G = checkerTable -> InternNanonFits b ->
  InternNanonOffStack b G -> SavedAtMiss b G input pins y ->
  NumericStringCall b G input pins w r t y bits v rest ->
  ReturnWord b G (machine w).
Proof.
  intros Layout Size Table Fits Off (initial & w0 & r0 & t0 & x &
    Names & Reader & Outer & Inner & Find & Miss & Old) Call.
  destruct (miss_to_push b G input pins (machine t0) x y Layout Table Fits Off Find Miss bits)
    as [z [next [Head [Entry _]]]].
  destruct (push_path _ _ _ _ _ _ _ _ _ _ _ Call) as [z1 [next1 [Other Path]]].
  rewrite Head in Other. injection Other as Same _. subst z1.
  destruct (path_keeps b G input pins w0 r0 t0 z (conj Outer (conj Inner Entry)))
    as [Dist0 Keep0].
  destruct (path_keeps b G input pins w r t z Path) as [Dist Keep].
  pose proof (reader_distance _ _ _ _ _ _ _ _ _ Reader) as Offset.
  pose proof (names_distance _ _ _ _ Names) as Distance.
  refine (word_bytes b G (machine w0) (machine w) Layout Size Old _).
  intros q _ Above.
  transitivity (dmem (machine z) q).
  - symmetry. apply Keep. right. lia.
  - apply Keep0. right. lia.
Qed.
End X64RomReturnOrigin.
