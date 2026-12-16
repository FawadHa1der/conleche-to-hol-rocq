(** Start before the second fstat RET. The stat buffer is in the
    service's current memory. Only availability of its size word is
    required, even for the speculative load on the failure path. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64LoadRange
  X64CallHoare X64SetupStoreBytes X64ExecutionBound X64MainMoves X64PrintGuard
  X64ELFMapping X64OutputSteps X64OutputFrame X64OutputCalls X64OutputPaths X64OutputDispatch
  X64OutputReturn X64CallerSelect X64MainArgvReturn X64MainTest32 X64MainDec32
  X64MainOpenReturn X64MainMapDecode X64MainCloseDecode X64MainReadFallback
  X64MainReadSize AguaLPhysicalLayout AguaLPhysicalMemory.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64LoadRange
  X64CallHoare X64SetupStoreBytes X64ExecutionBound X64MainMoves X64PrintGuard
  X64ELFMapping X64OutputSteps X64OutputFrame X64OutputCalls X64OutputPaths
  X64OutputReturn X64CallerSelect X64MainArgvReturn X64MainTest32 X64MainDec32
  X64MainOpenReturn X64MainMapDecode X64MainCloseDecode X64MainReadFallback
  X64MainReadSize AguaLPhysicalLayout AguaLPhysicalMemory.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainReadMalloc.

Definition mallocArgs d := setReg d RDI (regs d R13).
Definition mallocCall b d := callState (mallocArgs d) (site b 1498554).
Definition MallocRequest f b sp jobs path desc cap out :=
  regs out RDI = cap /\ regs out R13 = cap /\ 1 <= U cap <= halfModulus /\
  regs out RBX = path /\ regs out RBP = desc /\ regs out RSP = address sp /\
  load 8 (dmem out) (regs out RSP) = Some (U (site b 1498554)) /\
  load 8 (dmem out) (address (sp+40)) = Some (U jobs) /\ ImageAt f b (dmem out).

Local Opaque W U load store closeExecute.

Lemma malloc_run b d bits :
  SizeAt (dmem d) b -> Ready d ->
  drive closeExecute 2 (State d (site b 1498546)) bits =
    Some (State (mallocCall b d) (site b 2633376),bits).
Proof.
  intros Code Free.
  pose proof (move64 b 1498546 1498549 d bits passSize RDI R13 eq_refl
    ltac:(intro; reflexivity) (subbytes _ b 1498516 sizeText 30 passSize eq_refl Code)
    ltac:(cbn [passSize List.length]; lia)) as Arg.
  pose proof (direct_call b 1498549 1498554 2633376 1134822 (mallocArgs d) bits mallocDisp
    eq_refl eq_refl eq_refl eq_refl Free
    (subbytes _ b 1498516 sizeText 33 (B 232 :: mallocDisp) eq_refl Code)) as Call.
  refine (follow _ _ _ _ _ _ _ 1 _ _ (known _ _ _ _ _ _ _ Arg) _).
  exact (follow _ _ _ _ _ _ _ 0 _ _ (known _ _ _ _ _ _ _ Call) eq_refl).
Qed.

Lemma size_field d sp size :
  callSP d = address sp -> load 8 (dmem d) (address (sp+240)) = Some (U size) ->
  Slot d 232 size.
Proof.
  intros Push Field. unfold Slot. rewrite (caller_stack d sp Push), address_offset.
  replace (sp+8+232)%nat with (sp+240)%nat by lia. exact Field.
Qed.

(** Keep the capacity calculation out of the CALL conversion. Its
    MOV, LEA and CMOV instructions write only RCX and R13. *)
Definition CapacityFrame (d a : data) :=
  dmem a = dmem d /\
  forall r, r <> RCX -> r <> R13 -> regs a r = regs d r.

Lemma kept_set d a r v :
  r = RCX \/ r = R13 -> CapacityFrame d a -> CapacityFrame d (setReg a r v).
Proof.
  intros Which [Mem Regs]. split; [exact Mem|].
  intros q C N. cbn [regs setReg]. rewrite putReg_other by (destruct Which; congruence).
  exact (Regs q C N).
Qed.

Lemma kept_flags d a f :
  CapacityFrame d a -> CapacityFrame d (setFlags a f).
Proof. exact (fun H => H). Qed.

Lemma kept_select d a c :
  CapacityFrame d a -> CapacityFrame d (selectDefault a c).
Proof. intro H. unfold selectDefault. apply kept_set; [right; reflexivity|exact H]. Qed.

Lemma kept_choice d size bits : CapacityFrame d (chosen d size bits).
Proof.
  unfold chosen, errorChoice. apply kept_select. unfold tested32. apply kept_flags.
  unfold sizeChoice. apply kept_select.
  unfold seeded. apply kept_set; [left; reflexivity|].
  unfold X64OutputDispatch.tested. apply kept_flags.
  unfold candidate. apply kept_set; [right; reflexivity|].
  apply kept_set; [left; reflexivity|].
  split; [reflexivity|]. intros. reflexivity.
Qed.

Lemma malloc_request f b sp jobs path desc cap a :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  callSP a = address sp -> regs a R13 = cap -> 1 <= U cap <= halfModulus ->
  regs a RBX = path -> regs a RBP = desc ->
  load 8 (dmem a) (address (sp+40)) = Some (U jobs) -> ImageAt f b (dmem a) ->
  MallocRequest f b sp jobs path desc cap (mallocCall b a) /\
  dmem (mallocCall b a) = store 8 (dmem a) (address sp) (U (site b 1498554)).
Proof.
  intros Low Above Fit SP Cap Bound Path FD Jobs Image.
  assert (Write : dmem (mallocCall b a) =
    store 8 (dmem a) (address sp) (U (site b 1498554))) by (rewrite <- SP; reflexivity).
  split; [|exact Write].
  split; [exact Cap|]. split; [exact Cap|]. split; [exact Bound|].
  split; [exact Path|]. split; [exact FD|].
  split; [exact SP|]. split; [exact (@call_return_word (mallocArgs a) (site b 1498554))|].
  split.
  - rewrite Write, store_preserves_disjoint_word by exact (apart sp Fit). exact Jobs.
  - rewrite Write. apply keep_store; [exact Low|exact Above|lia|exact Image].
Qed.

Local Opaque chosen mallocCall.

Theorem second_return f b sp jobs path desc sent stop p bits :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  FileAt f 1494420 sizeText -> SecondRequest f b sp jobs path desc sent ->
  BufferFrame b sp sent stop p -> (exists x, load 8 (dmem stop) (address (sp+240)) = Some x) ->
  exists size out, load 8 (dmem stop) (address (sp+240)) = Some (U size) /\
    drive closeExecute 10 (State stop p) bits =
      Some (State out (site b 2633376),skip (skip bits)) /\
    MallocRequest f b sp jobs path desc (wanted (low stop RAX) size) out /\
    dmem out = store 8 (dmem stop) (address sp) (U (site b 1498554)).
Proof.
  intros Low Above Fit File (_ & _ & Path & FD & Pos & Return & Jobs & Image)
    (Frame & KeepFD & KeepPath & KeepJobs) [x Access].
  destruct (popped f b sent stop p (site b 1498516) bits Image Return Frame)
    as (Ret & Loaded & Push & Word).
  set (d := retData stop). set (size := W x).
  assert (Read : load 8 (dmem stop) (address (sp+240)) = Some (U size)).
  { unfold size. rewrite (@load_word_range _ _ _ Access). exact Access. }
  pose proof (size_loaded _ _ _ Loaded File) as Code.
  pose proof (choose_capacity b d bits size Code
    (size_field d sp size (eq_trans Push Pos) Read)) as Choose.
  destruct (kept_choice d size bits) as [Mem Regs].
  set (a := chosen d size bits) in *.
  change (dmem a = dmem stop) in Mem.
  assert (SP : callSP a = address sp).
  { unfold callSP. rewrite (Regs RSP ltac:(discriminate) ltac:(discriminate)).
    exact (eq_trans Push Pos). }
  assert (Free : Ready a).
  { unfold Ready. rewrite SP, Mem, <- Pos. exists (U (site b 1498516)). exact Word. }
  assert (Text : SizeAt (dmem a) b) by (rewrite Mem; exact Code).
  pose proof (X64MainMoves.drive_more closeExecute 1 7 _ _ _ _ _ _
    (lift_map _ _ _ _ (lift_argv _ _ _ _ (lift_test _ _ _ _ Ret))) Choose) as Steps.
  exists size,(mallocCall b a). split; [exact Read|]. split.
  - exact (X64MainMoves.drive_more closeExecute 8 2 _ _ _ _ _ _ Steps
      (malloc_run b a (skip (skip bits)) Text Free)).
  - assert (PathA : regs a RBX = path).
    { rewrite (Regs RBX ltac:(discriminate) ltac:(discriminate)). exact (eq_trans KeepPath Path). }
    assert (FdA : regs a RBP = desc).
    { rewrite (Regs RBP ltac:(discriminate) ltac:(discriminate)). exact (eq_trans KeepFD FD). }
    assert (JobsA : load 8 (dmem a) (address (sp+40)) = Some (U jobs)).
    { rewrite Mem. exact (eq_trans KeepJobs Jobs). }
    assert (ImageA : ImageAt f b (dmem a)) by (rewrite Mem; exact Loaded).
    rewrite <- Mem.
    exact (malloc_request f b sp jobs path desc (wanted (low stop RAX) size) a
      Low Above Fit SP (chosen_capacity d size bits) (capacity_range _ _) PathA FdA JobsA ImageA).
Qed.

End X64MainReadMalloc.
Print Assumptions X64MainReadMalloc.second_return.
