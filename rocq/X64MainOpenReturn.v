(** Join the actual open CALL to the first fstat request. The input
    [sp] is the incoming CALL slot. RET restores RSP to sp+8, so main
    saves jobs at sp+40 and begins its first stat buffer at sp+48. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare
  X64ExecutionBound X64MainMoves X64PrintGuard X64ELFMapping X64OutputExecution
  X64OutputSteps X64OutputFrame X64OutputCalls X64OutputReturn X64MainArgvReturn
  X64MainTest32 X64MainDec32 X64MainOpen X64MainFstat AguaLGenLea
  AguaLPhysicalLayout AguaLPhysicalMemory.
Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare X64ExecutionBound
  X64MainMoves X64PrintGuard X64ELFMapping X64OutputExecution X64OutputSteps
  X64OutputFrame X64OutputCalls X64OutputReturn X64MainArgvReturn X64MainTest32
  X64MainDec32 X64MainOpen X64MainFstat AguaLGenLea AguaLPhysicalLayout AguaLPhysicalMemory.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64MainOpenReturn.

Definition OpenFrame b sent stop p :=
  RetFrame b sent stop p /\
  regs stop RBX = regs sent RBX /\ regs stop R12 = regs sent R12.

Definition FstatRequest f b sp jobs path desc out :=
  regs out RDI = desc /\ regs out RBP = desc /\
  regs out RSI = address (sp+48) /\ regs out R12 = path /\
  regs out RSP = address sp /\
  load 8 (dmem out) (regs out RSP) = Some (U (site b 1498405)) /\
  load 8 (dmem out) (address (sp+40)) = Some (U jobs) /\
  ImageAt f b (dmem out).

Definition afterStores b sp jobs m :=
  store 8 (store 8 m (address (sp+40)) (U jobs)) (address sp) (U (site b 1498405)).

Local Opaque W U add sub load store argvExecute testExecute.

Lemma caller_stack d sp :
  callSP d = address sp -> regs d RSP = address (sp+8).
Proof.
  intro SP. rewrite <- (call_return_stack d), SP.
  unfold address. rewrite W_add_W. apply (f_equal W). lia.
Qed.

Lemma apart sp : Z.of_nat (sp+48) < wordModulus ->
  DisjointWords (address sp) (address (sp+40)).
Proof.
  intros Fit i j I J Eq. rewrite !address_offset in Eq.
  apply (f_equal U) in Eq. rewrite !address_value in Eq by lia. lia.
Qed.

Lemma slot_addresses d sp : callSP d = address sp ->
  jobsWord d = address (sp+40) /\ buffer d = address (sp+48).
Proof.
  intro SP. unfold jobsWord, buffer. rewrite (caller_stack d sp SP), !address_offset.
  split; apply (f_equal address); lia.
Qed.

Lemma prepare_memory d sp jobs :
  callSP d = address sp -> regs d RBX = jobs ->
  dmem (prepared d) = store 8 (dmem d) (address (sp+40)) (U jobs).
Proof.
  intros Slot Jobs. rewrite <- Jobs, <- (proj1 (slot_addresses d sp Slot)). reflexivity.
Qed.

Lemma request_regs b d :
  regs (statCall b (prepared d)) RDI = fd d /\
  regs (statCall b (prepared d)) RBP = fd d /\
  regs (statCall b (prepared d)) RSI = buffer d /\
  regs (statCall b (prepared d)) R12 = regs d R12 /\
  regs (statCall b (prepared d)) RSP = callSP d.
Proof.
  unfold statCall. rewrite call_stack.
  rewrite !call_register by discriminate. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
Qed.

Theorem request f b sp jobs path d bits :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  ImageAt f b (dmem d) -> FileAt f 1494282 statText ->
  callSP d = address sp -> Ready d -> regs d RBX = jobs -> regs d R12 = path ->
  (exists x, load 8 (dmem d) (address (sp+40)) = Some x) ->
  exists out, drive argvExecute 5 (State d (site b 1498386)) bits =
    Some (State out (site b 2633328),bits) /\
    FstatRequest f b sp jobs path (fd d) out /\
    dmem out = afterStores b sp jobs (dmem d).
Proof.
  intros Low Above Fit Image Code Slot Free Jobs Path Room.
  destruct (slot_addresses d sp Slot) as [At Buffer].
  pose proof (prepare_memory d sp jobs Slot Jobs) as Mem.
  assert (After : ImageAt f b (dmem (prepared d))).
  { rewrite Mem. apply keep_store; [exact Low|lia|lia|exact Image]. }
  assert (Live : Ready (prepared d)).
  { change (exists x, load 8 (dmem (prepared d)) (callSP d) = Some x).
    unfold Ready in Free. rewrite Slot in Free. rewrite Mem, Slot.
    rewrite store_preserves_disjoint_word; [exact Free|].
    apply disjoint_words_sym. exact (apart sp Fit). }
  assert (Both : dmem (statCall b (prepared d)) = afterStores b sp jobs (dmem d)).
  { change (store 8 (dmem (prepared d)) (callSP d) (U (site b 1498405)) =
      afterStores b sp jobs (dmem d)).
    rewrite Mem, Slot. reflexivity. }
  rewrite <- At in Room.
  pose proof (save_jobs b d bits (stat_loaded _ _ _ Image Code) Room) as Spill.
  pose proof (stat_call b (prepared d) bits (stat_loaded _ _ _ After Code) Live) as Call.
  exists (statCall b (prepared d)). split.
  - exact (X64MainMoves.drive_more argvExecute 2 3 _ _ _ _ _ _ Spill Call).
  - split; [|exact Both].
    destruct (request_regs b d) as (Arg & Saved & Buf & Name & SP).
    split; [exact Arg|]. split; [exact Saved|]. split; [exact (eq_trans Buf Buffer)|].
    split; [exact (eq_trans Name Path)|]. split; [exact (eq_trans SP Slot)|].
    split; [exact (@call_return_word (statArgs (prepared d)) (site b 1498405))|].
    split.
    + rewrite Both. unfold afterStores.
      rewrite store_preserves_disjoint_word by exact (apart sp Fit). apply load_store_word.
    + change (ImageAt f b (store 8 (dmem (prepared d)) (callSP d) (U (site b 1498405)))).
      rewrite Slot. apply keep_store; [exact Low|exact Above|lia|exact After].
Qed.

(** Failure requires no room for a stack spill. The nonnegative path
    requests ownership only of the new jobs word. *)
Theorem open_return f b sp jobs path sent stop p bits :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  FileAt f 1494282 statText -> OpenRequest f b sp jobs path sent ->
  OpenFrame b sent stop p ->
  (sign32 (low stop RAX) < 0 ->
    drive argvExecute 3 (State stop p) bits =
      Some (State (testedResult (retData stop) bits) (site b 1499671),skip bits)) /\
  (0 <= sign32 (low stop RAX) ->
    (exists x, load 8 (dmem stop) (address (sp+40)) = Some x) ->
    exists out, drive argvExecute 8 (State stop p) bits =
      Some (State out (site b 2633328),skip bits) /\
      FstatRequest f b sp jobs path (fd stop) out /\
      dmem out = afterStores b sp jobs (dmem stop)).
Proof.
  intros Low Above Fit Code (_ & _ & _ & Path & Jobs & Slot & Return & Image)
    (Frame & KeepJobs & KeepPath).
  destruct (popped f b sent stop p (site b 1498378) bits Image Return Frame)
    as (Ret & Loaded & Push & Word).
  pose proof (open_branch b (retData stop) bits (stat_loaded _ _ _ Loaded Code)) as Branch.
  pose proof (X64MainMoves.drive_more argvExecute 1 2 _ _ _ _ _ _
    (lift_test _ _ _ _ Ret) Branch) as Run.
  change (low (retData stop) RAX) with (low stop RAX) in Run.
  split.
  - intro Error. rewrite (proj2 (Z.ltb_lt _ _) Error) in Run. exact Run.
  - intros Good Room. rewrite (proj2 (Z.ltb_ge _ _) Good) in Run.
    assert (Free : Ready (retData stop)).
    { unfold Ready. rewrite Push. exists (U (site b 1498378)). exact Word. }
    destruct (request f b sp jobs path (testedResult (retData stop) bits) (skip bits)
      Low Above Fit Loaded Code (eq_trans Push Slot) Free
      (eq_trans KeepJobs Jobs) (eq_trans KeepPath Path) Room)
      as (out & Call & Sent & Mem).
    exists out. split; [|exact (conj Sent Mem)].
    exact (X64MainMoves.drive_more argvExecute 3 5 _ _ _ _ _ _ Run Call).
Qed.

(** fstat may write its buffer. Only the saved job count, return frame
    and two live nonvolatile registers are required at the next RET. *)
Definition FstatFrame b sp sent stop p :=
  RetFrame b sent stop p /\
  regs stop RBP = regs sent RBP /\ regs stop R12 = regs sent R12 /\
  load 8 (dmem stop) (address (sp+40)) = load 8 (dmem sent) (address (sp+40)).

Theorem stat_return f b sp jobs path desc sent stop p bits :
  FileAt f 1494282 statText -> FstatRequest f b sp jobs path desc sent ->
  FstatFrame b sp sent stop p ->
  let out := testedResult (retData stop) bits in
  drive argvExecute 3 (State stop p) bits = Some (State out
    (site b (if negb (low stop RAX =? 0) then 1498498 else 1498409)),skip bits) /\
  regs out RBP = desc /\ regs out R12 = path /\ regs out RSP = address (sp+8) /\
  load 8 (dmem out) (address (sp+40)) = Some (U jobs) /\
  dmem out = dmem stop /\ ImageAt f b (dmem out) /\ Ready out.
Proof.
  intros Code (_ & BP & _ & Path & Slot & Return & Jobs & Image)
    (Frame & KeepBP & KeepPath & KeepJobs) out.
  destruct (popped f b sent stop p (site b 1498405) bits Image Return Frame)
    as (Ret & Loaded & Push & Word).
  pose proof (stat_branch b (retData stop) bits (stat_loaded _ _ _ Loaded Code)) as Branch.
  split; [exact (X64MainMoves.drive_more argvExecute 1 2 _ _ _ _ _ _
    (lift_test _ _ _ _ Ret) Branch)|].
  split; [exact (eq_trans KeepBP BP)|]. split; [exact (eq_trans KeepPath Path)|].
  split; [exact (caller_stack (retData stop) sp (eq_trans Push Slot))|].
  split; [exact (eq_trans KeepJobs Jobs)|]. split; [reflexivity|]. split; [exact Loaded|].
  change (exists x, load 8 (dmem stop) (callSP (retData stop)) = Some x).
  rewrite Push. exists (U (site b 1498405)). exact Word.
Qed.

End X64MainOpenReturn.
Print Assumptions X64MainOpenReturn.open_return X64MainOpenReturn.stat_return.
