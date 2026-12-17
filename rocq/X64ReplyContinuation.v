(** A forward continuation of the chosen check_a path. The numeric
    witness after check_a needs a physical frame independent of the
    chosen ABI terminal. Its two outstanding components are stated
    as premises, never inferred from the comparison with that terminal. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Frames X64Abi X64DeclineBytes X64DriverEntryBytes
  X64ExecutionBound X64NumericExecution X64CodeOverlay X64AbiOverlay X64TextImage
  X64AbiMemRelHidden X64InternalImage X64CheckerSetup X64CheckerTrampoline
  X64ReaderAfterStores X64DriverNumericCheckA X64FrontRejectSource
  X64DriverCheckAReturn X64DriverCheckAComplete X64ReplyRows X64ReplyResult
  X64ReplyStatus X64ReplyFinish X64ReplyRoute X64ReplyFrame X64ReplyChoice
  AguaLPhysicalLayout AguaLStatementPost AguaLAbiLayout AguaLAbiCall
  AguaLAbiDescriptorValues AguaLAbiGlobalCell AguaLAbiModeSetup
  AguaLDriverCallerWord AguaLTrampolineExit AguaLCheckerImage AguaLDriverObservation
  AguaL AguaCheckerTable AguaCheckerAbi X64MainMoves AguaCheckerCompleteDriverExecution.
Import ListNotations X64Words X64 X64Memory X64Frames X64Abi X64DeclineBytes X64DriverEntryBytes
  X64ExecutionBound X64NumericExecution X64CodeOverlay X64AbiOverlay X64TextImage
  X64AbiMemRelHidden X64InternalImage X64CheckerSetup X64CheckerTrampoline
  X64ReaderAfterStores X64DriverNumericCheckA X64FrontRejectSource
  X64DriverCheckAReturn X64DriverCheckAComplete X64ReplyRows X64ReplyResult
  X64ReplyStatus X64ReplyFinish X64ReplyRoute X64ReplyFrame X64ReplyChoice
  AguaLPhysicalLayout AguaLStatementPost AguaLAbiLayout AguaLAbiCall
  AguaLAbiDescriptorValues AguaLAbiGlobalCell AguaLAbiModeSetup
  AguaLDriverCallerWord AguaLTrampolineExit AguaLCheckerImage AguaLDriverObservation.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ReplyContinuation.
Local Opaque checkerTable checkerText checkOriginal abiNeed Nat.pow
  drive numericExecute.

Lemma recover_frame b d target base size ip pp sp input pins original :
  AbiCall base size ip pp sp input pins target d ->
  ModeSetupEntered checkerTable (abiGlobalOffset checkerTable 8) (W 3)
    (called b d target) original ->
  regs original R15 = address base /\ regs original RBX = regs d RBX /\
  regs original R12 = regs d R12 /\ regs original R13 = regs d R13 /\
  regs original R14 = regs d R14 /\ regs original RBP = regs d RBP.
Proof.
  intros Call [_ _ Registers _ _].
  pose proof (setup_register_base _ _ _ _ _ _ (call_registers Call)) as Base.
  repeat split; rewrite Registers by discriminate.
  all: first [reflexivity | exact Base].
Qed.

Definition Forward b G base sp input pins d target s :=
  exists ticks u,
    (ticks = 20%nat \/ ticks = 11%nat \/ ticks = 12%nat) /\
    Direct ticks s (State u (offset (routeStart b) 0)) /\
    FirstFrame b base sp d target u /\
    FirstBranch b G base sp input pins d target u.

Theorem continue_status b d target base size ip pp sp input pins u v w a s n r :
  0 <= b -> 2633170 + b < wordModulus ->
  AbiCall base size ip pp sp input pins target d -> driverNeed <= Z.of_nat size ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ReadyAtEnter b d target G sp input pins u -> ReadyAtCheckA b G sp input pins u v w a ->
  GPost G (stackHigh G) (machine a) (machine s) ->
  (n = 11%nat \/ n = 2%nat \/ n = 3%nat) ->
  Direct n s (State r (finishPC b)) -> Status b G input pins s r ->
  Forward b G base sp input pins d target s.
Proof.
  intros Low High Call Size Text G Entry Dispatch Frame Count Run Reply.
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
  destruct Finished as [Ticks [ReturnedFirst [_ [Back _]]]].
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
  refine (first_branch b G base size ip (List.length input) pp (List.length pins) sp
    input pins d target f Low High Layout eq_refl Apart _ StateF (returned_outcome ReturnedFirst)).
  exact (@driver_abi_return_word checkerTable base size ip pp sp input pins target d
    checker_abi_table_valid Call Small).
Qed.

Theorem continue_check_a b d target base size ip pp sp input pins u v w a s :
  0 <= b -> 2633170 + b < wordModulus ->
  AbiCall base size ip pp sp input pins target d -> driverNeed <= Z.of_nat size ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ReadyAtEnter b d target G sp input pins u -> ReadyAtCheckA b G sp input pins u v w a ->
  GPost G (stackHigh G) (machine a) (machine s) ->
  ((Stopped b input pins s /\ LoadedImage (checkerImage b) (dmem (machine s))) \/
   exists m, Normal b G input pins m s) ->
  Forward b G base sp input pins d target s.
Proof.
  intros Low High Call Size Text G Entry Dispatch Frame Cases.
  destruct Cases as [[Stop Image]|[m OK]].
  - destruct (stopped_status b G input pins s Low High Image Stop)
      as (n & r & Run & Reply & Why).
    refine (continue_status b d target base size ip pp sp input pins u v w a s n r
      Low High Call Size Text Entry Dispatch Frame _ Run Reply).
    right. destruct Why as [[Two _]|[e [Count _]]]; [left; exact Two|exact Count].
  - pose proof (proj1 (proj2 (proj2 (proj2 Dispatch)))) as Layout.
    assert (Small : (abiNeed checkerTable <= size)%nat).
    { rewrite <- checker_entry_size in Size. apply Nat2Z.inj_le in Size.
      unfold drvNeed in Size. lia. }
    pose proof (text_apart _ _ _ _ _ _ _ _ _ Text) as Apart.
    assert (Away : LayoutApart (checkerImage b) G).
    { exact (abi_layout_apart (checkerImage b) checkerTable base size ip (List.length input)
        pp (List.length pins) sp checker_abi_table_valid
        (abi_call_geometry checkerTable _ _ _ _ _ _ _ _ _ Call Small) Apart). }
    destruct (normal_status b G input pins m s Low High Layout eq_refl Away OK)
      as [Run [Reply _]].
    exact (continue_status b d target base size ip pp sp input pins u v w a s 11
      (successful G (machine s)) Low High Call Size Text Entry Dispatch Frame
      (or_introl eq_refl) Run Reply).
Qed.

(** The returned step counts are measured from the actual check_a
    completion. Concatenate a chosen miss-to-exit trace on exactly its
    residual stream. No uniqueness or first-hit condition on target. *)
Theorem chosen_forward b G base sp input pins d target s y k bits last :
  drive numericExecute k y bits = Some (s,last) ->
  Forward b G base sp input pins d target s ->
  exists n f,
    drive numericExecute (k+n) y bits = Some (f,last) /\
    ((21 <= n <= 33)%nat) /\
    ((pc f = target /\
      Returned G sp d (checkOriginal input pins) (machine f) /\
      LoadedImage (checkerImage b) (dmem (machine f)) /\
      (checkerDriverFirst input pins = AguaL.Error AguaL.OutOfFuel \/
        SourceReply (checkerDriverResult input pins) (machine f))) \/
     (pc f = seqPC b /\ LoadedImage (checkerImage b) (dmem (machine f)) /\
      regs (machine f) RSP = address sp /\ regs (machine f) R8 = address base /\
      regs (machine f) RSI = W 0 /\
      load 8 (dmem (machine f)) (address sp) = Some (U (donePC b)) /\
      exists vs m, checkOriginal input pins = AguaL.Ok (vs,m) /\
        halfModulus <= U (hd (W 0) vs) /\
        regs (machine f) RDX = sub (hd (W 0) vs) (W halfModulus) /\
        (checkerDriverFirst input pins = AguaL.Error AguaL.OutOfFuel \/
          checkerDriverResult input pins = checkerDriverSecond (regs (machine f) RDX) m))).
Proof.
  intros Prefix (ticks & u & Count & ToRoute & _ & Choice).
  destruct Choice as [(n & final & Len & Done & ReturnedFinal & Image & _ & _ & _ & _ & Short)
    |[Run [Image [_ [Large [SP [Base [SI [DX [Back [_ Source]]]]]]]]]]].
  - exists (ticks+n)%nat,(State final target).
    split; [exact (X64MainMoves.drive_more _ _ _ _ _ _ _ _ _ Prefix
      (direct_more ticks n _ _ _ ToRoute Done last))|].
    split; [lia|]. left. exact (conj eq_refl (conj ReturnedFinal (conj Image Short))).
  - exists (ticks+10)%nat,(State (second b u) (seqPC b)).
    split; [exact (X64MainMoves.drive_more _ _ _ _ _ _ _ _ _ Prefix
      (direct_more ticks 10 _ _ _ ToRoute Run last))|].
    split; [lia|]. right. split; [reflexivity|].
    split; [exact Image|]. split; [exact SP|]. split; [exact Base|].
    split; [exact SI|]. split; [exact Back|].
    destruct Source as (vs & m & OK & Val & _ & _ & Short).
    exists vs,m. split; [exact OK|]. split; [rewrite <- Val; exact Large|].
    split; [rewrite <- Val; exact DX|exact Short].
Qed.
End X64ReplyContinuation.
