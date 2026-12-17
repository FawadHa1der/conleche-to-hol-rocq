(** Strengthen the first return with the actual RDX on hardware
    exhaustion. This suffices to discharge the shorter-fuel alternative
    on every active route without requiring a prior terminal reply. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Abi X64DeclineBytes X64DriverEntryBytes
  X64ExecutionBound X64NumericExecution X64CodeOverlay X64TextImage
  X64AbiMemRelHidden X64InternalImage X64CheckerSetup X64CheckerCallBytes
  X64ReaderAfterStores X64DriverNumericCheckA X64FrontRejectSource
  X64DriverCheckAReturn X64ReplyRows X64ReplyResult X64ReplyStatus
  X64ReplyFinish X64ReplyRoute X64ReplyFrame X64ReplyChoice X64ReplyContinuation
  X64ActualCheckA X64ActualSource
  AguaLPhysicalLayout AguaLProtectedMemory AguaLStatementPost AguaLAbiLayout
  AguaLAbiCall AguaLDriverCallerWord AguaLTrampolineExit AguaLCheckerImage
  AguaCheckerTable AguaCheckerAbi AguaCheckerCompleteDriverExecution.
Import ListNotations X64Words X64 X64Memory X64Abi X64DeclineBytes X64DriverEntryBytes
  X64ExecutionBound X64NumericExecution X64CodeOverlay X64TextImage
  X64AbiMemRelHidden X64InternalImage X64CheckerSetup X64CheckerCallBytes
  X64ReaderAfterStores X64DriverNumericCheckA X64FrontRejectSource
  X64DriverCheckAReturn X64ReplyRows X64ReplyResult X64ReplyStatus
  X64ReplyFinish X64ReplyRoute X64ReplyFrame X64ReplyChoice X64ReplyContinuation
  X64ActualCheckA X64ActualSource
  AguaLPhysicalLayout AguaLProtectedMemory AguaLStatementPost AguaLAbiLayout
  AguaLAbiCall AguaLDriverCallerWord AguaLTrampolineExit AguaLCheckerImage.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ActualStatus.
Local Opaque checkerTable checkerText checkOriginal checkerDriverFirst abiNeed Nat.pow
  drive numericExecute.

Lemma resource_path b G input pins s :
  0 <= b -> 2633170+b < wordModulus ->
  LoadedImage (checkerImage b) (dmem (machine s)) -> pc s = exhaustedPC b ->
  let d := setReg (machine s) RDX (W 1) in
  Direct 2 s (State d (finishPC b)) /\ Status b G input pins s d.
Proof.
  destruct s as [u p]. cbn [pc machine]. intros Low High Image PC. subst p.
  pose proof (reply_slice b _ Low High Image) as Code.
  split.
  - assert (Entry : exhaustedPC b = offset (replyStart b) 2).
    { unfold exhaustedPC. rewrite reply_address. f_equal. lia. }
    rewrite Entry.
    eapply (direct_step u (State (setReg u RDX (W 1)) (offset (replyStart b) 9))
      (reply_2 b) Code).
    { intro bits. unfold Effect. cbn [interp readOp]. rewrite writeReg64. reflexivity. }
    eapply (direct_step (setReg u RDX (W 1)) _ (reply_9 b) Code);
      [intro bits; reflexivity|apply direct_end].
  - constructor; [exact Image|constructor; [reflexivity|apply pres_refl]|left; reflexivity].
Qed.

Lemma qualified_status b G input pins a s :
  0 <= b -> 2633170 + b < wordModulus ->
  LayoutOk G -> layoutTable G = checkerTable ->
  LayoutApart (checkerImage b) G ->
  U (regs (machine a) R15) = Z.of_nat (tableAddress G) ->
  BodyExit b G input pins a s ->
  exists n r, (n = 11%nat \/ n = 2%nat \/ n = 3%nat) /\
    Direct n s (State r (finishPC b)) /\ Status b G input pins s r /\
    (regs r RDX = W 1 \/ checkerDriverFirst input pins = checkOriginal input pins).
Proof.
  intros Low High Layout Table Apart Base Exit.
  destruct (body_class b G input pins a s Base Exit) as [[m Good]|[Stop [Empty|Real]]].
  - destruct Good as [PC TableReg Heap Image First [_ Original]].
    destruct (value_status b G input pins m s Low High Layout Table Apart
      PC TableReg Heap Image Original) as [Run [Post _]].
    exists 11%nat,(successful G (machine s)).
    exact (conj (or_introl eq_refl) (conj Run (conj Post
      (or_intror (eq_trans First (eq_sym Original)))))).
  - destruct (resource_path b G input pins s Low High (proj1 Exit) Empty) as [Run Post].
    exists 2%nat,(setReg (machine s) RDX (W 1)).
    exact (conj (or_intror (or_introl eq_refl)) (conj Run (conj Post (or_introl eq_refl)))).
  - destruct (stopped_status b G input pins s Low High (proj1 Exit) Stop)
      as (n & r & Run & Post & Why).
    exists n,r. split.
    + right. destruct Why as [[Two _]|[e [Count _]]]; [left; exact Two|exact Count].
    + exact (conj Run (conj Post (or_intror Real))).
Qed.

Definition Precise b G base sp input pins d target s :=
  exists ticks u,
    (ticks = 20%nat \/ ticks = 11%nat \/ ticks = 12%nat) /\
    Direct ticks s (State u (offset (routeStart b) 0)) /\
    FirstFrame b base sp d target u /\
    (regs u RDX = W 1 \/ checkerDriverFirst input pins = checkOriginal input pins) /\
    FirstBranch b G base sp input pins d target u.

Lemma precise_forward b G base sp input pins d target s :
  Precise b G base sp input pins d target s ->
  Forward b G base sp input pins d target s.
Proof.
  intros (ticks & u & Count & Return & Frame & _ & Branch).
  exists ticks,u. exact (conj Count (conj Return (conj Frame Branch))).
Qed.

Theorem exact_return b d target base size ip pp sp input pins u v w a s n r :
  0 <= b -> 2633170 + b < wordModulus ->
  AbiCall base size ip pp sp input pins target d -> driverNeed <= Z.of_nat size ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ReadyAtEnter b d target G sp input pins u -> ReadyAtCheckA b G sp input pins u v w a ->
  GPost G (stackHigh G) (machine a) (machine s) ->
  (n = 11%nat \/ n = 2%nat \/ n = 3%nat) ->
  Direct n s (State r (finishPC b)) -> Status b G input pins s r ->
  (regs r RDX = W 1 \/ checkerDriverFirst input pins = checkOriginal input pins) ->
  Precise b G base sp input pins d target s.
Proof.
  intros Low High Call Size Text G Entry Dispatch Frame Count Run Reply Exact.
  assert (Need : (drvNeed checkerTable <= size)%nat).
  { apply Nat2Z.inj_le. rewrite checker_entry_size. exact Size. }
  assert (Small : (abiNeed checkerTable <= size)%nat) by (unfold drvNeed in Need; lia).
  pose proof (text_apart _ _ _ _ _ _ _ _ _ Text) as Apart.
  destruct (finish_frames b d target base size ip pp sp input pins u v w a s r
    Call Need Entry Dispatch Frame Reply) as [Saved Words].
  destruct Entry as [_ [Setup [Input _]]].
  destruct Dispatch as [_ [_ [_ [Layout _]]]].
  pose proof (return_first b G sp (machine u) input pins s r
    Low High eq_refl Input Saved Reply) as Finished.
  set (f := restored G (machine u) r).
  destruct Finished as [Ticks [ReturnedFirst [_ [Back [_ [_ StatusEq]]]]]].
  destruct (recover_frame b d target base size ip pp sp input pins (machine u) Call Setup)
    as [Base [BX [V12 [V13 [V14 BP]]]]].
  assert (StateF : FirstFrame b base sp d target f).
  { constructor.
    - exact (returned_stack ReturnedFirst).
    - exact (eq_trans (returned_r15 ReturnedFirst) Base).
    - exact (eq_trans (returned_rbx ReturnedFirst) BX).
    - exact (eq_trans (returned_r12 ReturnedFirst) V12).
    - exact (eq_trans (returned_r13 ReturnedFirst) V13).
    - exact (eq_trans (returned_r14 ReturnedFirst) V14).
    - exact (eq_trans (returned_rbp ReturnedFirst) BP).
    - exact Back.
    - exact Words.
    - exact (st_code _ _ _ _ _ _ Reply). }
  exists (n+9)%nat,f. split; [lia|].
  split; [exact (direct_more n 9 _ _ _ Run Ticks)|]. split; [exact StateF|].
  split.
  { destruct Exact as [Resource|Same]; [left; exact (eq_trans StatusEq Resource)|right; exact Same]. }
  refine (first_branch b G base size ip (List.length input) pp (List.length pins) sp
    input pins d target f Low High Layout eq_refl Apart _ StateF (returned_outcome ReturnedFirst)).
  exact (@driver_abi_return_word checkerTable base size ip pp sp input pins target d
    checker_abi_table_valid Call Small).
Qed.
End X64ActualStatus.
