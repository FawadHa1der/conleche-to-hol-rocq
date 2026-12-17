(** Recover the outer rom_names_to frame for the very same numeric suffix.
    The existential reader state in NumericStringCall need not coincide
    with that in the driver's prefix. Their protected bytes agree because
    both lead to the same nanon_push state on the same stream. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64ExecutionBound X64NumericExecution X64InternEntryBytes X64InternEntrySteps
  X64RomNamesBytes X64RomNamesHead X64RomNamesDispatch X64RomNameBytes X64RomNameDispatch
  X64FirstRomName X64InternNanonBytes X64InternNanonHead X64NanonFindMiss X64NanonPersistentCall
  X64RomChildFrame X64DriverInternCall X64DriverRomNames X64DriverNanonFind X64DriverNanonMiss
  X64DriverNanonPush X64DriverNanonReturn X64DriverAnonymousReturn X64DriverRomChild
  X64DriverRomParent X64DriverRomWord X64DriverRomBlock X64DriverRomSpan X64DriverRomScan
  X64DriverRomArena X64DriverRomCopyPrep X64DriverRomCopy X64DriverRomCommit
  X64DriverRomStringCall AguaLCheckLoadedPresize AguaLPhysicalLayout AguaLPhysicalFrame
  AguaLStatementPost AguaCheckerTable.
Import X64Words X64 X64Memory X64MemoryFrames X64ExecutionBound X64NumericExecution
  X64InternEntryBytes X64InternEntrySteps X64RomNamesBytes X64RomNamesHead X64RomNamesDispatch
  X64RomNameBytes X64RomNameDispatch X64FirstRomName X64InternNanonBytes X64InternNanonHead
  X64NanonFindMiss X64NanonPersistentCall X64RomChildFrame X64DriverInternCall X64DriverRomNames
  X64DriverNanonFind X64DriverNanonMiss X64DriverNanonPush X64DriverNanonReturn
  X64DriverAnonymousReturn X64DriverRomChild X64DriverRomParent X64DriverRomWord
  X64DriverRomBlock X64DriverRomSpan X64DriverRomScan X64DriverRomArena X64DriverRomCopyPrep
  X64DriverRomCopy X64DriverRomCommit X64DriverRomStringCall AguaLCheckLoadedPresize
  AguaLPhysicalLayout AguaLPhysicalFrame AguaLStatementPost.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomEqOrigin.
Local Opaque load checkerTable presized.

Definition OriginAtMiss b G input pins y :=
  let m := presized input pins in
  exists initial w r t x, AtRomNames b G m initial /\
    AtRomName b G m (W 0) (W 51) (W 1) (afterRomNamesCall b) (machine initial) w /\
    AtTagCall b G m (W 0) (afterRomNameCall b) (B 1) (machine w) r /\
    Recursion b G input pins r t /\
    AtFirstFind b G m (machine t) x /\ FirstMiss b G m x y.

Lemma keep_origins b d G base size sp input pins (P : state -> Prop) :
  ThroughMiss b d G base size sp input pins P ->
  ThroughMiss b d G base size sp input pins (fun y => OriginAtMiss b G input pins y /\ P y).
Proof.
  unfold ThroughMiss, ThroughFind. intro Run.
  eapply reaches_post; [|exact Run].
  intros initial s [Source [Traversal BodyRun]]. split; [exact Source|].
  split; [exact Traversal|].
  eapply total_post; [|exact BodyRun].
  intros start [Post Invoke]. split; [exact Post|].
  eapply intern_post; [|exact Invoke].
  intros u [At [Frame Step]]. split; [exact At|]. split; [exact Frame|].
  eapply intern_entry_post; [|exact Step].
  intros v [Ready [Saved [Kept Reader]]]. split; [exact Ready|].
  split; [exact Saved|]. split; [exact Kept|].
  eapply names_post_mono; [|exact Reader].
  intros w [Entered Read]. split; [exact Entered|].
  unfold ToFirstFind in Read |- *. eapply rom_name_post; [|exact Read].
  intros t [r [Parent [Anon Find]]]. exists r. split; [exact Parent|]. split; [exact Anon|].
  eapply intern_nanon_post; [|exact Find]. intros x [AtX Lookup]. split; [exact AtX|].
  eapply nanon_find_post_map; [|exact Lookup]. intros y [Miss [Same Result]].
  split; [exact Miss|]. split; [exact Same|]. split; [|exact Result].
  exists v,w,r,t,x. exact (conj Ready (conj Entered (conj Parent (conj Anon (conj AtX Miss))))).
Qed.

Definition PushPath b G input pins w r t z :=
  AtTagCall b G (presized input pins) (W 0) (afterRomNameCall b) (B 1) (machine w) r /\
  Recursion b G input pins r t /\ FirstPush b G input pins (machine t) z.

Lemma push_path b G input pins w r t y bits v rest :
  NumericStringCall b G input pins w r t y bits v rest ->
  exists z next, drive numericExecute 14 y bits = Some (z,next) /\
    PushPath b G input pins w r t z.
Proof.
  intros [_ [u0 [m0 [Commit _]]] _].
  destruct Commit as [_ [u1 [m1 [Copy _]]] _ _].
  destruct Copy as [_ [u2 [m2 [Prep _]]] _ _].
  destruct Prep as [_ [u3 [m3 [Arena _]]] _ _].
  destruct Arena as [_ [u4 [m4 [Scan _]]] _ _].
  destruct Scan as [_ [u5 [m5 [Span _]]] _ _].
  destruct Span as [_ [u6 [m6 [Word _]]] _ _].
  destruct Word as [_ [u7 [m7 [Parent _]]] _ _ _].
  destruct Parent as [_ [u8 [m8 [Child _]]] _ _ _].
  destruct Child as [_ Outer Inner [u9 [m9 [Anon _]]] _ _ _].
  destruct Anon as [_ [u10 [m10 [Push _]]] _ _ _].
  destruct Push as [_ [z [next [Run [Entry _]]]]].
  exists z,next. exact (conj Run (conj Outer (conj Inner Entry))).
Qed.

Lemma path_keeps b G input pins w r t z :
  PushPath b G input pins w r t z ->
  U (regs (machine z) RSP) = U (regs (machine w) RSP) - 296 /\
  NamesKept G (machine w) (machine z).
Proof.
  intros [Outer [Inner Last]].
  pose proof (push_entry _ _ _ _ _ _ Last) as Push.
  pose proof (tc_distance _ _ _ _ _ _ _ _ Outer) as R.
  pose proof (tc_distance _ _ _ _ _ _ _ _ Inner) as T.
  pose proof (push_distance _ _ _ _ _ _ Push) as Z0.
  split; [lia|]. intros q Safe.
  assert (R0 : ~ InStack G (Z.to_nat (U q)) \/ U (regs (machine r) RSP) <= U q)
    by (destruct Safe as [Off|Above]; [left; exact Off|right; lia]).
  assert (T0 : ~ InStack G (Z.to_nat (U q)) \/ U (regs (machine t) RSP) <= U q)
    by (destruct Safe as [Off|Above]; [left; exact Off|right; lia]).
  exact (eq_trans (push_keep _ _ _ _ _ _ Push q T0)
    (eq_trans (tc_keep _ _ _ _ _ _ _ _ Inner q R0) (tc_keep _ _ _ _ _ _ _ _ Outer q Safe))).
Qed.

Record OuterSlots b G d : Prop := {
  outer_bounds : FrameBounds G d 6;
  outer_space : U (regs d RSP) - Z.of_nat (stackLow G) = 1073741656;
  outer_start : NameSlot d 1 (W 0);
  outer_count : NameSlot d 2 (W 51);
  outer_index : NameSlot d 3 (W 1);
  outer_return : NameSlot d 6 (afterRomNamesCall b)
}.

Lemma move_slots G d t i v :
  LayoutOk G -> FrameBounds G d 6 -> regs t RSP = regs d RSP ->
  NamesKept G d t -> (i <= 6)%nat -> NameSlot d i v -> NameSlot t i v.
Proof.
  intros Layout Bounds SP Keep I Read. unfold NameSlot in Read |- *.
  rewrite SP, <- Read. apply load_ext. intros k K. rewrite offset_add.
  apply Keep. right.
  unfold offset. rewrite U_W, Z.mod_small; [lia|].
  pose proof (layout_stack_end Layout). pose proof (U_range (regs d RSP)).
  unfold FrameBounds, frameTop in Bounds. lia.
Qed.

Theorem suffix_slots b G input pins w r t y bits v rest :
  LayoutOk G -> layoutTable G = checkerTable -> InternNanonFits b ->
  InternNanonOffStack b G -> OriginAtMiss b G input pins y ->
  NumericStringCall b G input pins w r t y bits v rest ->
  OuterSlots b G (machine w).
Proof.
  intros Layout Table Fits Off [initial [w0 [r0 [t0 [x
    [Names [Entered [Outer [Inner [Find Miss]]]]]]]]]] Call.
  destruct (miss_to_push b G input pins (machine t0) x y Layout Table Fits Off Find Miss bits)
    as [z [next [Head [Entry _]]]].
  destruct (push_path _ _ _ _ _ _ _ _ _ _ _ Call) as [z1 [next1 [Other Path]]].
  rewrite Head in Other. injection Other as Same _. subst z1.
  destruct (path_keeps b G input pins w0 r0 t0 z (conj Outer (conj Inner Entry)))
    as [Dist0 Keep0].
  destruct (path_keeps b G input pins w r t z Path) as [Dist Keep].
  assert (SP : regs (machine w) RSP = regs (machine w0) RSP).
  { rewrite <- (W_U (regs (machine w) RSP)), <- (W_U (regs (machine w0) RSP)).
    f_equal. lia. }
  assert (Common : NamesKept G (machine w0) (machine w)).
  { intros q Safe. rewrite <- (Keep0 q Safe). symmetry.
    apply Keep. now rewrite SP. }
  pose proof (reader_distance _ _ _ _ _ _ _ _ _ Entered) as Offset.
  pose proof (names_distance _ _ _ _ Names) as Distance.
  assert (Bounds : FrameBounds G (machine w0) 6).
  { pose proof (names_bounds _ _ _ _ Names) as Initial.
    pose proof (reader_bounds _ _ _ _ _ _ _ _ _ Entered) as Here.
    unfold FrameBounds, frameTop in *. lia. }
  constructor.
  - unfold FrameBounds, frameTop. rewrite SP. exact Bounds.
  - rewrite SP. lia.
  - exact (move_slots G _ _ 1 _ Layout Bounds SP Common ltac:(lia)
      (reader_cursor _ _ _ _ _ _ _ _ _ Entered)).
  - exact (move_slots G _ _ 2 _ Layout Bounds SP Common ltac:(lia)
      (reader_count _ _ _ _ _ _ _ _ _ Entered)).
  - exact (move_slots G _ _ 3 _ Layout Bounds SP Common ltac:(lia)
      (reader_base _ _ _ _ _ _ _ _ _ Entered)).
  - exact (move_slots G _ _ 6 _ Layout Bounds SP Common ltac:(lia)
      (reader_caller_return _ _ _ _ _ _ _ _ _ Entered)).
Qed.

End X64RomEqOrigin.
Print Assumptions X64RomEqOrigin.keep_origins X64RomEqOrigin.suffix_slots.
