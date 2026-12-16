(** Both ways to the filename read. Opening the file needs a current
    eight-byte argv pointer only after the argc test. A foreign frame
    does not silently identify the returned memory with the original. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare
  X64ExecutionBound X64MainMoves X64PrintGuard X64ELFMapping X64OutputExecution
  X64OutputSteps X64OutputFrame X64OutputCalls X64OutputReturn X64MainArgv
  X64MainTest32 X64MainArgvBranch X64MainArgvReturn X64MainDec32 X64MainStrtol
  X64MainOpen AguaLPhysicalLayout.
Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare X64ExecutionBound
  X64MainMoves X64PrintGuard X64ELFMapping X64OutputExecution X64OutputSteps
  X64OutputFrame X64OutputCalls X64OutputReturn X64MainArgv X64MainTest32
  X64MainArgvBranch X64MainArgvReturn X64MainDec32 X64MainStrtol X64MainOpen
  AguaLPhysicalLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64MainStrtolReturn.

Definition ParseFrame b sent stop p :=
  RetFrame b sent stop p /\
  regs stop RBP = regs sent RBP /\ regs stop R14 = regs sent R14.

(** The first integer is the original argument count, the second is
    the required count. The prefix runs from a pre-RET state to the
    common CMP instruction. *)
Definition Route f b sp jobs m ptr initial bits rest (n : nat) (actual needed : Z) :=
  (actual <> needed ->
   exists out, drive argvExecute (n+2)%nat initial bits =
     Some (State out (site b 1499077),rest)) /\
  (actual = needed ->
   forall path, load 8 m ptr = Some (U path) ->
   exists out, drive argvExecute (n+7)%nat initial bits =
     Some (State out (site b 2633312),skip (skip rest)) /\
     OpenRequest f b sp jobs path out /\
     dmem out = store 8 m (address sp) (U (site b 1498378))).

Local Opaque W U add sub load store argvExecute testExecute.

Lemma route f b sp jobs m ptr initial bits rest n (actual needed : Z) d :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+8) < wordModulus ->
  drive argvExecute n initial bits = Some (State d (site b 1498353),rest) ->
  ImageAt f b m -> FileAt f 1494240 pathText -> dmem d = m ->
  Ready d -> callSP d = address sp -> regs d RBX = jobs ->
  offset (regs d R14) 8 = ptr ->
  (low d RBP = 2 <-> actual = needed) ->
  Route f b sp jobs m ptr initial bits rest n actual needed.
Proof.
  intros Low Above Fit Run Image File Memory Free SP Jobs Arg Count.
  subst m ptr.
  pose proof (path_loaded f b _ Image File) as Code.
  pose proof (count_branch b d rest Code) as Branch.
  split.
  - intro Wrong. assert (Ne : low d RBP <> 2) by (intro Eq; exact (Wrong (proj1 Count Eq))).
    rewrite (proj2 (Z.eqb_neq _ _) Ne) in Branch.
    exists (countedArgs d). exact (X64MainMoves.drive_more argvExecute n 2 _ _ _ _ _ _ Run Branch).
  - intros Right path Read. rewrite (proj2 (Z.eqb_eq _ _) (proj2 Count Right)) in Branch.
    destruct (X64MainOpen.send f b sp (countedArgs d) rest jobs path
      Low Above Fit Image Code Free SP Jobs Read) as (out & Call & Sent & Stored).
    exists out. split; [|exact (conj Sent Stored)].
    exact (X64MainMoves.drive_more argvExecute n 7 _ _ _ _ _ _ Run
      (X64MainMoves.drive_more argvExecute 2 5 _ _ _ _ _ _ Branch Call)).
Qed.

Lemma original_count d k :
  0 <= k < 2147483648 -> (low d RDI = k <-> argc d = k).
Proof.
  intro Bound. change (low d RDI = k <-> sign32 (low d RDI) = k).
  pose proof (low_range d RDI). unfold sign32.
  destruct (low d RDI <? 2147483648) eqn:Sign; [reflexivity|].
  apply Z.ltb_ge in Sign. lia.
Qed.

Lemma saved_count d stop :
  regs stop RBP = W (lo32 (U (regs d RDI))) -> low stop RBP = low d RDI.
Proof.
  intro Saved. change (lo32 (U (regs stop RBP)) = low d RDI).
  rewrite Saved. apply low_word. exact (low_range d RDI).
Qed.

Theorem without_option f b sp d arg stop p bits :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+8) < wordModulus ->
  callSP d = address sp -> FileAt f 1494240 pathText ->
  noOption f b d arg stop p bits ->
  Route f b sp (W 0) (dmem stop) (offset (regs d RSI) 8)
    (State stop p) bits (skip (skip bits)) 4 (argc d) 2.
Proof.
  intros Low Above Fit Slot File (Run & Zero & SP & BP & Argv & _ & Memory & Image & Free).
  set (next := decided (retData stop) bits).
  refine (route f b sp (W 0) (dmem stop) (offset (regs d RSI) 8)
    (State stop p) bits (skip (skip bits)) 4 (argc d) 2 next Low Above Fit
    (lift_test _ _ _ _ Run) Image File Memory (ex_intro _ _ Free) _ Zero _ _).
  - change (sub (regs (decided (retData stop) bits) RSP) (W 8) = address sp).
    rewrite SP. exact Slot.
  - exact (f_equal (fun x => offset x 8) Argv).
  - rewrite (saved_count d next BP). apply original_count. lia.
Qed.

Definition parseSent b d bits :=
  parseCall b (decided (retData d) bits) (skip (skip bits)).

(** Here [entry] and [ep] describe the state just before strncmp RET,
    [stop] and [p] the state just before strtol RET. *)
Theorem with_option f b sp d arg entry ep bits stop p :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+8) < wordModulus ->
  callSP d = address sp -> FileAt f 1494240 pathText -> 2 <= argc d ->
  strtolRequest f b d arg entry ep bits ->
  ParseFrame b (parseSent b entry bits) stop p ->
  let more := skip (skip (skip bits)) in
  drive argvExecute 9 (State entry ep) bits =
    Some (State (parseSent b entry bits) (site b 2633296),more) /\
  (jobCount stop <= 0 ->
    drive argvExecute 4 (State stop p) more =
      Some (State (jobTest (retData stop) more) (site b 1499596),skip more)) /\
  (0 < jobCount stop ->
    Route f b sp (regs stop RAX) (dmem stop) (offset (regs d RSI) 16)
      (State stop p) more (skip more) 6 (argc d) 3).
Proof.
  intros Low Above Fit Slot File Min
    (Before & _ & _ & _ & _ & SP & BP & Argv & _ & Return & _ & Image)
    (Frame & KeepBP & KeepArgv) more.
  set (sent := parseSent b entry bits).
  destruct (popped f b sent stop p (site b 1498336) more Image Return Frame)
    as (Ret & Loaded & Push & Word).
  pose proof (path_loaded f b _ Loaded File) as Code.
  pose proof (job_branch b (retData stop) more Code) as Check.
  pose proof (X64MainMoves.drive_more argvExecute 1 3 _ _ _ _ _ _
    (lift_test _ _ _ _ Ret) Check) as Run.
  change (jobCount (retData stop)) with (jobCount stop) in Run.
  split; [exact (lift_test _ _ _ _ Before)|]. split.
  - intro Error. rewrite (proj2 (Z.leb_le _ _) Error) in Run. exact Run.
  - intro Good. rewrite (proj2 (Z.leb_gt _ _) Good) in Run.
    pose proof (shift_args b (jobTest (retData stop) more) (skip more) Code) as Shift.
    set (next := shifted (retData stop) more).
    assert (Free : Ready next).
    { change (exists x, load 8 (dmem stop) (callSP (retData stop)) = Some x).
      rewrite Push. exists (U (site b 1498336)). exact Word. }
    assert (Stack : callSP next = address sp) by exact (eq_trans Push (eq_trans SP Slot)).
    assert (Count : low (retData stop) RBP = low d RDI)
      by exact (saved_count d stop (eq_trans KeepBP BP)).
    refine (route f b sp (regs stop RAX) (dmem stop) (offset (regs d RSI) 16)
      (State stop p) more (skip more) 6 (argc d) 3 next Low Above Fit
      (X64MainMoves.drive_more argvExecute 4 2 _ _ _ _ _ _ Run Shift)
      Loaded File eq_refl Free Stack eq_refl _ _).
    + unfold next. rewrite shifted_arg, offset_add.
      exact (f_equal (fun x => offset x 16) (eq_trans KeepArgv Argv)).
    + assert (Bound : 1 <= low (retData stop) RBP).
      { rewrite Count. change (2 <= sign32 (low d RDI)) in Min.
        unfold sign32 in Min. destruct (low d RDI <? 2147483648); lia. }
      unfold next. rewrite (shifted_count _ _ Bound), Count.
      rewrite <- (original_count d 3 ltac:(lia)). lia.
Qed.

End X64MainStrtolReturn.
Print Assumptions X64MainStrtolReturn.without_option X64MainStrtolReturn.with_option.
