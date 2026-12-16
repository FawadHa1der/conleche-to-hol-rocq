(** If malloc returns null the next instruction calls __errno_location.
    Otherwise the initial read receives the allocator's pointer and the
    exact capacity. The service returning a writable buffer remains open. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64CallHoare X64ExecutionBound
  X64MainMoves X64PrintGuard X64ELFMapping X64OutputExecution X64OutputSteps
  X64OutputFrame X64OutputDispatch X64OutputReturn X64MainArgvReturn X64MainTest32
  X64MainDec32 X64MainOpenReturn X64MainMapDecode X64MainCloseDecode X64MainClose
  X64MainReadRequest X64MainReadFallback X64MainReadMalloc X64MainReadNop
  X64MainReadStart AguaLPhysicalLayout.
Import X64Words X64 X64Memory X64CallHoare X64ExecutionBound X64MainMoves X64PrintGuard
  X64ELFMapping X64OutputExecution X64OutputSteps X64OutputFrame X64OutputDispatch
  X64OutputReturn X64MainArgvReturn X64MainTest32 X64MainDec32 X64MainOpenReturn
  X64MainMapDecode X64MainCloseDecode X64MainClose X64MainReadRequest X64MainReadFallback
  X64MainReadMalloc X64MainReadNop X64MainReadStart AguaLPhysicalLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64MainReadEntry.

Definition MallocFrame b sp sent stop p :=
  BufferFrame b sp sent stop p /\ regs stop R13 = regs sent R13.

Definition FirstRead f b sp jobs path desc cap ptr out :=
  ReadRequest f b sp jobs desc cap (W 0) ptr out /\
  regs out RSI = ptr /\ regs out RDX = cap /\ regs out RBX = path /\
  1 <= U cap <= halfModulus.

Local Opaque W U load store closeExecute readExecute.

Lemma first_read f b sp jobs path desc cap ptr d bits :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  FileAt f 1494496 readText -> InputReady f b sp jobs (W 0) ptr d ->
  regs d RBX = path -> regs d RBP = desc -> regs d R13 = cap -> 1 <= U cap <= halfModulus ->
  exists out, drive readExecute 5 (State d (site b 1498592)) bits =
    Some (State out (site b 2633392),bits) /\
    FirstRead f b sp jobs path desc cap ptr out /\
    dmem out = store 8 (dmem d) (address sp) (U (site b 1498609)).
Proof.
  intros Low Above Top File Input Path FD Cap Bound.
  destruct (read_request f b sp jobs desc cap (W 0) ptr d bits
    Low Above Top File Input FD Cap) as (out & Run & Request & Write).
  assert (Same : out = readCall b d).
  { destruct Input as (_ & _ & _ & _ & Image & Free).
    pose proof (read_run b d bits (read_loaded _ _ _ Image File) Free) as Canon.
    rewrite Canon in Run. injection Run as Eq. symmetry. exact Eq. }
  exists out. split; [exact (lift_close _ _ _ _ Run)|]. split; [|exact Write].
  split; [exact Request|].
  destruct Request as (_ & Ptr & Length & _).
  rewrite add_zero in Ptr. split; [exact Ptr|]. split.
  - unfold sub in Length. rewrite (U_W 0) in Length.
    change (regs out RDX = W (U cap - 0)) in Length.
    rewrite Z.sub_0_r, W_U in Length. exact Length.
  - split; [rewrite Same; exact Path|exact Bound].
Qed.

Theorem malloc_return f b sp jobs path desc cap sent stop p bits :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  FileAt f 1494458 startText -> FileAt f 1494496 readText ->
  MallocRequest f b sp jobs path desc cap sent -> MallocFrame b sp sent stop p ->
  (regs stop RAX = W 0 ->
    exists out, drive readExecute 3 (State stop p) bits =
      Some (State out (site b 1499633),skip bits) /\
      regs out RBX = path /\ dmem out = dmem stop) /\
  (regs stop RAX <> W 0 ->
    exists out, drive readExecute 14 (State stop p) bits =
      Some (State out (site b 2633392),skip (skip bits)) /\
      FirstRead f b sp jobs path desc cap (regs stop RAX) out /\
      dmem out = store 8 (dmem stop) (address sp) (U (site b 1498609))).
Proof.
  intros Low Above Top File Read (_ & Cap & Bound & Path & FD & Pos & Return & Jobs & Image)
    [Preserved KeepCap].
  destruct Preserved as (Frame & KeepFD & KeepPath & KeepJobs).
  destruct (popped f b sent stop p (site b 1498554) bits Image Return Frame)
    as (Ret & Loaded & Push & Word).
  set (d := retData stop). set (a := tested d RAX bits).
  pose proof (start_loaded _ _ _ Loaded File) as Code.
  pose proof (pointer_guard b d bits Code) as Guard.
  pose proof (X64MainMoves.drive_more closeExecute 1 2 _ _ _ _ _ _
    (lift_map _ _ _ _ (lift_argv _ _ _ _ (lift_test _ _ _ _ Ret))) Guard) as Start.
  pose proof (lift_close _ _ _ _ Start) as Run.
  change (regs d RAX) with (regs stop RAX) in Run.
  assert (Zero : U (W 0) = 0) by (rewrite U_W; reflexivity).
  split.
  - intro Null. rewrite Null, Zero, Z.eqb_refl in Run. exists a.
    split; [exact Run|]. split; [exact (eq_trans KeepPath Path)|reflexivity].
  - intro Nonnull.
    assert (Nonzero : U (regs stop RAX) <> 0).
    { intro Bad. apply Nonnull, U_injective. rewrite Bad. symmetry. exact Zero. }
    rewrite (proj2 (Z.eqb_neq _ _) Nonzero) in Run.
    assert (Room : 1 <= U (regs a R13)).
    { change (1 <= U (regs stop R13)). rewrite KeepCap, Cap. exact (proj1 Bound). }
    pose proof (enter_read b a (skip bits) Code Room) as Init.
    set (r := started a (skip bits)).
    assert (Ready : InputReady f b sp jobs (W 0) (regs stop RAX) r).
    { split; [reflexivity|]. split; [reflexivity|].
      split; [exact (caller_stack d sp (eq_trans Push Pos))|].
      split; [exact (eq_trans KeepJobs Jobs)|]. split; [exact Loaded|].
      change (exists v, load 8 (dmem stop) (callSP (retData stop)) = Some v).
      rewrite Push. exists (U (site b 1498554)). exact Word. }
    destruct (first_read f b sp jobs path desc cap (regs stop RAX) r (skip (skip bits))
      Low Above Top Read Ready (eq_trans KeepPath Path) (eq_trans KeepFD FD)
      (eq_trans KeepCap Cap) Bound) as (out & Call & First & Write).
    exists out. split; [|exact (conj First Write)].
    exact (X64MainMoves.drive_more readExecute 9 5 _ _ _ _ _ _
      (X64MainMoves.drive_more readExecute 3 6 _ _ _ _ _ _ Run Init) Call).
Qed.

End X64MainReadEntry.
Print Assumptions X64MainReadEntry.first_read X64MainReadEntry.malloc_return.
