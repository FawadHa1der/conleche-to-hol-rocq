(** Link the first actual CALL in main to both successors of strncmp.
    The foreign body ends immediately before a RET. Only the image, the
    pushed eight bytes, RSP and three saved registers must survive. The
    return value and the rest of the data memory remain unrestricted. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare
  X64SetupStoreBytes X64ExecutionBound X64MainMoves X64PrintGuard X64ELFMapping
  X64OutputExecution X64OutputSteps X64OutputFrame X64OutputBytes X64OutputReturn
  X64OutputServiceRet X64CallerExecution X64PLTExecution X64MainAdvance X64MainArgv
  X64MainTest32 X64MainArgvBranch AguaLStackFrames AguaLPhysicalLayout.
Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare X64SetupStoreBytes
  X64ExecutionBound X64MainMoves X64PrintGuard X64ELFMapping X64OutputExecution
  X64OutputSteps X64OutputFrame X64OutputBytes X64OutputReturn X64OutputServiceRet
  X64CallerExecution X64PLTExecution X64MainAdvance X64MainArgv X64MainTest32
  X64MainArgvBranch AguaLStackFrames AguaLPhysicalLayout.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64MainArgvReturn.

Definition comparison b d arg :=
  callState (compareArgs b (checked d) arg) (site b 1498311).

Definition RetFrame b sent stop p :=
  BytesAt (dmem stop) p returnAccept /\
  regs stop RSP = regs sent RSP /\
  (forall i, (i < 8)%nat ->
    dmem stop (offset (regs sent RSP) i) = dmem sent (offset (regs sent RSP) i)) /\
  (forall a pos, Offsets a pos -> dmem stop (site b a) = dmem sent (site b a)).

Definition CompareFrame b sent stop p :=
  RetFrame b sent stop p /\
  regs stop RBP = regs sent RBP /\
  regs stop R14 = regs sent R14 /\ regs stop R15 = regs sent R15.

Local Opaque W U add sub testExecute load store.

(** Avoid unifying the complete CALL data with the state before the MOV
    when comparing two projections at R15. *)
Lemma parse_r15 b d bits :
  regs (parseCall b d bits) R15 = regs (digits d) R15.
Proof.
  unfold parseCall. rewrite call_register by discriminate.
  unfold parseArgs, narrowResult. cbn [regs setReg setFlags].
  rewrite !putReg_other by discriminate. reflexivity.
Qed.

(** Reusable for other services with an arbitrary return PC. *)
Lemma popped f b sent stop p target bits :
  ImageAt f b (dmem sent) ->
  load 8 (dmem sent) (regs sent RSP) = Some (U target) ->
  RetFrame b sent stop p ->
  drive testExecute 1 (State stop p) bits = Some (State (retData stop) target,bits) /\
  ImageAt f b (dmem stop) /\
  callSP (retData stop) = regs sent RSP /\
  load 8 (dmem stop) (regs sent RSP) = Some (U target).
Proof.
  intros Image Ret (Code & SP & Word & Text).
  assert (Read : load 8 (dmem stop) (regs sent RSP) = Some (U target)).
  { rewrite <- Ret. apply load_ext. exact Word. }
  split.
  - assert (Stack : load 8 (dmem stop) (regs stop RSP) = Some (U target))
      by (rewrite SP; exact Read).
    exact (lift_loop _ _ _ _ (lift_plt _ _ _ _
      (X64OutputServiceRet.execute_ret stop p target Code Stack bits))).
  - split.
    + intros a pos Range. rewrite (Text a pos Range). exact (Image a pos Range).
    + split; [|exact Read].
      change (sub (add (regs stop RSP) (W 8)) (W 8) = regs sent RSP).
      rewrite add_sub_restore. exact SP.
Qed.

Definition noOption f b d arg stop p bits :=
  let out := decided (retData stop) bits in
  drive testExecute 4 (State stop p) bits =
    Some (State out (site b 1498353),skip (skip bits)) /\
  regs out RBX = W 0 /\ regs out RSP = regs d RSP /\
  regs out RBP = W (lo32 (U (regs d RDI))) /\
  regs out R14 = regs d RSI /\ regs out R15 = arg /\
  dmem out = dmem stop /\ ImageAt f b (dmem out) /\
  load 8 (dmem out) (callSP out) = Some (U (site b 1498311)).

Definition strtolRequest f b d arg stop p bits :=
  let out := parseCall b (decided (retData stop) bits) (skip (skip bits)) in
  drive testExecute 9 (State stop p) bits =
    Some (State out (site b 2633296),skip (skip (skip bits))) /\
  regs out RDI = offset arg 7 /\ regs out RSI = W 0 /\ regs out RDX = W 10 /\
  regs out RBX = W 0 /\ regs out RSP = callSP d /\
  regs out RBP = W (lo32 (U (regs d RDI))) /\
  regs out R14 = regs d RSI /\ regs out R15 = offset arg 7 /\
  load 8 (dmem out) (regs out RSP) = Some (U (site b 1498336)) /\
  dmem out = store 8 (dmem stop) (callSP d) (U (site b 1498336)) /\
  ImageAt f b (dmem out).

Theorem successors f b sp d arg stop p bits :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+8) < wordModulus ->
  callSP d = address sp ->
  ImageAt f b (dmem (comparison b d arg)) -> FileAt f 1494215 optionText ->
  CompareFrame b (comparison b d arg) stop p ->
  (low stop RAX <> 0 -> noOption f b d arg stop p bits) /\
  (low stop RAX = 0 -> strtolRequest f b d arg stop p bits).
Proof.
  intros Low Above Fit Slot Image Code (Frame & Count & Argv & First).
  destruct (popped f b (comparison b d arg) stop p (site b 1498311) bits
    Image (call_return_word _ _) Frame) as (Ret & Loaded & SP & Read).
  change (callSP (retData stop) = callSP d) in SP.
  change (load 8 (dmem stop) (callSP d) = Some (U (site b 1498311))) in Read.
  assert (Restored : regs (retData stop) RSP = regs d RSP).
  { destruct Frame as (_ & Old & _).
    change (add (regs stop RSP) (W 8) = regs d RSP).
    rewrite Old. apply sub_add_restore. }
  pose proof (option_loaded _ _ _ Loaded Code) as At.
  pose proof (X64MainArgvBranch.result_branch b (retData stop) bits At) as Test.
  pose proof (X64MainMoves.drive_more testExecute 1 3 _ _ _ _ _ _ Ret Test) as Run.
  assert (Choice : different (retData stop) = negb (low stop RAX =? 0)) by reflexivity.
  rewrite Choice in Run.
  set (next := decided (retData stop) bits).
  assert (Free : load 8 (dmem next) (callSP next) = Some (U (site b 1498311))).
  { change (load 8 (dmem stop) (callSP (retData stop)) = Some (U (site b 1498311))).
    rewrite SP. exact Read. }
  split.
  - intro Different. rewrite (proj2 (Z.eqb_neq _ _) Different) in Run.
    split; [exact Run|]. split; [reflexivity|]. split; [exact Restored|].
    split; [exact Count|]. split; [exact Argv|]. split; [exact First|].
    split; [reflexivity|]. exact (conj Loaded Free).
  - intro Equal. rewrite (proj2 (Z.eqb_eq _ _) Equal) in Run.
    pose proof (parse_request b next (skip (skip bits)) At (ex_intro _ _ Free)) as Parse.
    assert (Digits : regs (digits next) R15 = offset arg 7).
    { rewrite digits_address. exact (f_equal (fun a => offset a 7) First). }
    assert (Push : callSP next = callSP d) by exact SP.
    assert (Mem : dmem (parseCall b next (skip (skip bits))) =
      store 8 (dmem stop) (callSP d) (U (site b 1498336))).
    { rewrite <- Push. reflexivity. }
    split; [exact (X64MainMoves.drive_more testExecute 4 5 _ _ _ _ _ _ Run Parse)|].
    split; [exact Digits|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [exact Push|]. split; [exact Count|].
    split; [exact Argv|].
    split; [exact (eq_trans (parse_r15 b next (skip (skip bits))) Digits)|].
    split; [exact (@call_return_word (parseArgs next (skip (skip bits))) (site b 1498336))|].
    split; [exact Mem|].
    change (ImageAt f b (dmem (parseCall b next (skip (skip bits))))).
    rewrite Mem, Slot. exact (keep_store f b _ sp _ Low Above Fit Loaded).
Qed.

(** The same concrete state both reaches the comparison PLT and
    supplies the frame for its return. No string result is assumed. *)
Theorem dispatch f b sp d arg bits :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+8) < wordModulus ->
  ImageAt f b (dmem d) -> FileAt f 1494177 argvText -> FileAt f 3764 jobsText ->
  FileAt f 1494215 optionText ->
  2 <= argc d -> load 8 (dmem d) (offset (regs d RSI) 8) = Some (U arg) ->
  callSP d = address sp -> (exists v, load 8 (dmem d) (address sp) = Some v) ->
  let sent := comparison b d arg in
  drive testExecute 9 (State d (site b 1498273)) bits =
    Some (State sent (site b 2633280),bits) /\
  regs sent RDI = arg /\ regs sent RSI = site b 3764 /\ regs sent RDX = W 7 /\
  JobsAt (dmem sent) b /\ ImageAt f b (dmem sent) /\
  (forall stop p, CompareFrame b sent stop p ->
    (low stop RAX <> 0 -> noOption f b d arg stop p bits) /\
    (low stop RAX = 0 -> strtolRequest f b d arg stop p bits)).
Proof.
  intros Low Above Fit Image Prefix Jobs Code Count Arg Slot Owned sent.
  destruct (X64MainArgv.file_request f b sp d arg bits Low Above Fit Image Prefix Jobs
    Count Arg Slot Owned) as (out & Run & Same & Ptr & Text & Len & _ & _ & _ & _ & _ & Keep & Bytes).
  subst out.
  split; [exact (lift_loop _ _ _ _ (lift_plt _ _ _ _ (lift_caller _ _ _ _ Run)))|].
  split; [exact Ptr|]. split; [exact Text|]. split; [exact Len|].
  split; [exact Bytes|]. split; [exact Keep|]. intros stop p Frame.
  exact (successors f b sp d arg stop p bits Low Above Fit Slot Keep Code Frame).
Qed.

(** Returning with any comparison word satisfies the register and
    memory frame when the return opcode is already in the image. *)
Lemma result_frame b sent p v :
  BytesAt (dmem sent) p returnAccept ->
  CompareFrame b sent (setReg sent RAX v) p.
Proof.
  intro Ret. split; [|split; [reflexivity|split; reflexivity]].
  split; [exact Ret|]. split; [reflexivity|].
  split; intros; reflexivity.
Qed.

End X64MainArgvReturn.
Print Assumptions X64MainArgvReturn.popped X64MainArgvReturn.dispatch.
