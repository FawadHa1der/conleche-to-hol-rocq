(** Discharge the linked-image condition also for early stops. A genuine
    GPost over the chosen check_a execution is still required, because a
    numeric drive alone does not frame the caller or ban writes to text. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Abi X64DeclineBytes X64DriverEntryBytes
  X64SetupStoreBytes X64CodeOverlay X64TextImage X64AbiOverlay X64AbiMemRelHidden
  X64InternalImage X64CheckerSetup X64CheckerEntryFrame X64CheckerCodeFrame
  X64CheckerCallInput X64CheckerCallBytes X64CheckModeRun X64CheckModeEntry
  X64RomNamesBytes X64DriverRomBlock X64ReaderAfterStores X64DriverNumericCheckA
  X64DriverCheckAReturn X64DriverCheckAComplete X64ReplyResult X64ReplyContinuation
  AguaLTable AguaLCompileProgram AguaLCompilerFuel AguaLPhysicalLayout AguaLProtectedMemory
  AguaLStatementPost AguaLEntryArgumentLayout AguaLTrampolineInput
  AguaLTrampolineSetupInput AguaLTrampolineCaller AguaLTrampolineBurn
  AguaLAbiLayout AguaLAbiCall AguaLCheckerImage
  AguaCheckerTable AguaCheckerAbi.
Import ListNotations X64Words X64 X64Memory X64Abi X64DeclineBytes X64DriverEntryBytes
  X64SetupStoreBytes X64CodeOverlay X64TextImage X64AbiOverlay X64AbiMemRelHidden
  X64InternalImage X64CheckerSetup X64CheckerEntryFrame X64CheckerCodeFrame
  X64CheckerCallInput X64CheckerCallBytes X64CheckModeRun X64CheckModeEntry
  X64RomNamesBytes X64DriverRomBlock X64ReaderAfterStores X64DriverNumericCheckA
  X64DriverCheckAReturn X64DriverCheckAComplete X64ReplyResult X64ReplyContinuation
  AguaLTable AguaLCompileProgram AguaLCompilerFuel AguaLPhysicalLayout AguaLProtectedMemory
  AguaLStatementPost AguaLEntryArgumentLayout AguaLTrampolineInput
  AguaLTrampolineSetupInput AguaLTrampolineCaller AguaLTrampolineBurn
  AguaLAbiLayout AguaLAbiCall AguaLCheckerImage.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ReplyMapped.
Local Opaque Nat.pow abiNeed checkerTable checkerText setupInput modeHeap.

Lemma image_gpost G image d u :
  LayoutApart image G -> LoadedImage image (dmem d) ->
  GPost G (stackHigh G) d u -> LoadedImage image (dmem u).
Proof.
  intros Apart Loaded Frame q v Byte.
  rewrite (pres_outside (gp_memory Frame)); [exact (Loaded q v Byte)|].
  intro Bad. unfold WritableAddress,Writable in Bad.
  assert (Cell : LayoutCell G (Z.to_nat (U q))).
  { destruct Bad as [Stack|[Array|[Result|Global]]].
    - right. left. exact Stack.
    - right. right. exact Array.
    - left. exact (result_in_table Result).
    - left. exact (global_in_table Global). }
  pose proof (Apart _ Cell) as NoneHere.
  rewrite address_coordinate, Byte in NoneHere. discriminate.
Qed.

Lemma image_prologue b base size ip ni pp np sp q value :
  driverNeed <= Z.of_nat size ->
  AbiImageApart (checkerImage b) base size ip ni pp np sp ->
  checkerImage b q = Some value ->
  ClearOfSaves (abiLayout checkerTable base ip ni pp np) sp q.
Proof.
  intros Size Apart Byte.
  set (G := abiLayout checkerTable base ip ni pp np).
  pose proof (@save_table_end G 0 eq_refl) as Limit.
  change (Z.of_nat base + (args checkerTable + 8*0) = Z.of_nat (tableEnd G)) in Limit.
  rewrite (proj2 (proj2 checker_return_info)) in Limit.
  unfold driverNeed in Size.
  intros x Cases Equal. subst q.
  assert (Here : AbiAddress base size ip ni pp np sp x).
  { left. destruct Cases; [left|right]; lia. }
  rewrite (Apart x Here) in Byte. discriminate.
Qed.

Theorem image_at_check_a b d target base size ip pp sp input pins u v w a :
  AbiCall base size ip pp sp input pins target d -> driverNeed <= Z.of_nat size ->
  LoadedImage (checkerImage b) (dmem d) ->
  AbiImageApart (checkerImage b) base size ip (List.length input) pp (List.length pins) sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  LayoutApart (checkerImage b) G ->
  ReadyAtEnter b d target G sp input pins u -> ReadyAtCheckA b G sp input pins u v w a ->
  LoadedImage (checkerImage b) (dmem (machine a)).
Proof.
  intros Call Size Image Apart G Away [_ [Setup [Input _]]]
    [[_ [Exact Entered]] [[C _] [Branch [Layout _]]]].
  pose proof (@branch_execution _ _ _ _ _ _ _ Branch) as Mode.
  rewrite (@mode3_memory _ _ _ _ Mode), (@check_state _ _ _ _ _ _ _ _ _ C).
  assert (SP : U (regs (burned (machine v)) RSP) = Z.of_nat (stackHigh G)).
  { rewrite burned_frame by discriminate.
    exact (@entered_stack_value G _ _ _ _ _ _ _ Layout Entered). }
  pose proof (@entry_call_post G (burned (machine v)) (afterCall b) SP
    (abi_stack_call_room checkerTable base ip (List.length input) pp (List.length pins))) as Push.
  refine (image_gpost G (checkerImage b) _ _ Away _ Push).
  rewrite burned_memory, Exact. intros q value Byte.
  rewrite (prologue_frame G sp _ _ q Input
    (image_prologue b base size ip (List.length input) pp (List.length pins) sp q value Size Apart Byte)).
  rewrite (checker_entry_frame b d target base size ip pp sp input pins (machine u) q
    Call Size Setup); [exact (Image q value Byte)|].
  intros x Cases Equal. subst q.
  assert (Here : AbiAddress base size ip (List.length input) pp (List.length pins) sp x).
  { left. destruct Cases; [left|right]; lia. }
  rewrite (Apart x Here) in Byte. discriminate.
Qed.

(** This is the continuation of mapped_first_miss on its own physical
    witness. The earlier ABI terminal and its comparison are unused. *)
Theorem mapped_reply b d target base size ip pp sp input pins extra u v w a s :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  2633170 + b < wordModulus ->
  BytesAt (dmem d) (W (1500476+b)) checkerText ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ReadyAtEnter b d target G sp input pins u -> ReadyAtCheckA b G sp input pins u v w a ->
  GPost G (stackHigh G) (machine a) (machine s) ->
  (Stopped b input pins s \/ exists m, Normal b G input pins m s) ->
  Forward b G base sp input pins d target s.
Proof.
  intros (Call & Size & _ & _ & [Low _] & _) High Bytes Text G Entry Dispatch Frame Cases.
  refine (continue_check_a b d target base size ip pp sp input pins u v w a s
    Low High Call Size Text Entry Dispatch Frame _).
  destruct Cases as [Stop|OK]; [left|right; exact OK].
  split; [exact Stop|].
  assert (Small : (abiNeed checkerTable <= size)%nat).
  { rewrite <- checker_entry_size in Size. apply Nat2Z.inj_le in Size.
    unfold drvNeed in Size. lia. }
  pose proof (text_apart _ _ _ _ _ _ _ _ _ Text) as Apart.
  assert (Away : LayoutApart (checkerImage b) G).
  { exact (abi_layout_apart (checkerImage b) checkerTable base size ip (List.length input)
      pp (List.length pins) sp checker_abi_table_valid
      (abi_call_geometry checkerTable _ _ _ _ _ _ _ _ _ Call Small) Apart). }
  assert (Original : LoadedImage (checkerImage b) (dmem d)).
  { exact (text_loaded (1500476+b) checkerText (dmem d) Bytes). }
  exact (image_gpost G (checkerImage b) _ _ Away
    (image_at_check_a b d target base size ip pp sp input pins u v w a
      Call Size Original Apart Away Entry Dispatch) Frame).
Qed.
End X64ReplyMapped.
