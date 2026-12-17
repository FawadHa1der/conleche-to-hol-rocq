(** Use the original residual bits at the real check_a entry for the
    compiler-selected exit. Order that exit and the new continuation
    against each other witness. Equality transfers the frame to the
    same endpoint. Strict order retains an actual residual drive. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Abi X64Memory X64SetupStoreBytes X64CodeOverlay
  X64ExecutionBound X64NumericExecution X64MainMoves X64TextImage
  X64AbiMemRelHidden X64InternalImage X64CheckerSetup X64CheckModeEntry
  X64RomNamesBytes X64DriverRomBlock X64ReaderAfterStores X64DriverNumericCheckA
  X64MatchedSegment X64DriverNumericOrder X64ReplyRows X64ReplyContinuation
  X64ReplyMapped X64ActualCheckA X64ActualSource X64ActualStatus X64ActualReply
  AguaLPhysicalLayout AguaLStatementPost AguaLAbiLayout AguaLAbiCall
  AguaLCheckerGuarded AguaLCheckerImage
  AguaCheckerTable AguaCheckerAbi.
Import ListNotations X64Words X64 X64Abi X64Memory X64SetupStoreBytes X64CodeOverlay
  X64ExecutionBound X64NumericExecution X64MainMoves X64TextImage
  X64AbiMemRelHidden X64InternalImage X64CheckerSetup X64CheckModeEntry
  X64RomNamesBytes X64DriverRomBlock X64ReaderAfterStores X64DriverNumericCheckA
  X64MatchedSegment X64DriverNumericOrder X64ReplyRows X64ReplyContinuation
  X64ReplyMapped X64ActualCheckA X64ActualSource X64ActualStatus X64ActualReply
  AguaLPhysicalLayout AguaLStatementPost AguaLAbiLayout AguaLAbiCall
  AguaLCheckerGuarded AguaLCheckerImage.
Open Scope string_scope.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64ActualAligned.
Local Opaque Nat.pow abiNeed checkerTable checkerText drive numericExecute
  checkACount Ordered Precise Routed Forward.

Definition currentStart b d := State d (W (1675062+b)).

Definition Relative b d G base sp input pins target bits a k s tail n f :=
  forall j t rest,
    drive numericExecute j (currentStart b d) bits = Some (t,rest) ->
    Ordered (checkACount+k)%nat s tail j t rest /\
    Ordered (checkACount+k+n)%nat f tail j t rest /\
    (j = (checkACount+k)%nat ->
       t = s /\ rest = tail /\
       GPost G (stackHigh G) (machine a) (machine t) /\
       Forward b G base sp input pins d target t).

Lemma relative_order b d G base sp input pins target bits a k s tail n f :
  drive numericExecute (checkACount+k) (currentStart b d) bits = Some (s,tail) ->
  drive numericExecute (checkACount+k+n) (currentStart b d) bits = Some (f,tail) ->
  GPost G (stackHigh G) (machine a) (machine s) ->
  Precise b G base sp input pins d target s ->
  Relative b d G base sp input pins target bits a k s tail n f.
Proof.
  intros Body Path Frame Why j t rest Trace.
  split; [exact (order_two _ _ _ _ _ _ _ _ Body Trace)|].
  split; [exact (order_two _ _ _ _ _ _ _ _ Path Trace)|].
  intro Count. rewrite Count, Body in Trace. injection Trace as Same Keep.
  subst t rest. split; [reflexivity|]. split; [reflexivity|].
  exact (conj Frame (precise_forward _ _ _ _ _ _ _ _ _ Why)).
Qed.

Definition AlignedReply b d target base size ip pp sp input pins bits a mid :=
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  exists limit,
    (forall flags, exists m u more, (m <= limit)%nat /\
      drive numericExecute m a flags = Some (u,more) /\ BodyExit b G input pins a u) /\
    exists k s tail n f,
      (k <= limit)%nat /\
      drive numericExecute k a mid = Some (s,tail) /\
      drive numericExecute (checkACount+k) (currentStart b d) bits = Some (s,tail) /\
      BodyExit b G input pins a s /\
      GPost G (stackHigh G) (machine a) (machine s) /\
      Classified b G input pins s /\
      Precise b G base sp input pins d target s /\
      (21 <= n <= 33)%nat /\ Direct n s f /\
      drive numericExecute (checkACount+k+n) (currentStart b d) bits = Some (f,tail) /\
      Routed b base size ip pp sp input pins d target f /\
      Relative b d G base sp input pins target bits a k s tail n f.

Theorem same_stream_reply b d target base size ip pp sp input pins extra
    bits steps terminal rest mid u v w a :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  2633170 + b < wordModulus ->
  BytesAt (dmem d) (W (1500476+b)) checkerText ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  ReadyAtEnter b d target G sp input pins u ->
  SplitAtCheckA b d target bits steps terminal rest mid u v w a ->
  ReadyAtCheckA b G sp input pins u v w a ->
  AlignedReply b d target base size ip pp sp input pins bits a mid.
Proof.
  intros (Call & Size & Input & Pins & [Low _] & _) High Bytes Text G Entry Split Dispatch.
  assert (Need : (drvNeed checkerTable <= size)%nat).
  { apply Nat2Z.inj_le. rewrite checker_entry_size. exact Size. }
  assert (Small : (abiNeed checkerTable <= size)%nat) by (unfold drvNeed in Need; lia).
  assert (Fits : CheckerFits size input pins) by exact (conj Need (conj Input Pins)).
  pose proof (text_apart _ _ _ _ _ _ _ _ _ Text) as Apart.
  assert (Away : LayoutApart (checkerImage b) G).
  { exact (abi_layout_apart (checkerImage b) checkerTable base size ip (List.length input)
      pp (List.length pins) sp checker_abi_table_valid
      (abi_call_geometry checkerTable _ _ _ _ _ _ _ _ _ Call Small) Apart). }
  pose proof (text_loaded (1500476+b) checkerText (dmem d) Bytes) as Original.
  pose proof (image_at_check_a b d target base size ip pp sp input pins u v w a
    Call Size Original Apart Away Entry Dispatch) as Image.
  pose proof Dispatch as [_ [_ [At [Layout _]]]].
  destruct (actual_call b G sp (machine u) input pins (machine w) a
    Low High Layout eq_refl Image Away At) as [limit Exec].
  exists limit. split; [exact Exec|].
  destruct (Exec mid) as (k & s & tail & Bound & Run & Exit).
  pose proof (drive_more numericExecute checkACount k _ _ _ _ _ _ (proj1 (proj1 Split)) Run) as Full.
  pose proof (call_frame b G input pins a s (@branch_bounds _ _ _ _ _ _ _ At) Exit) as Frame.
  pose proof (@branch_table _ _ _ _ _ _ _ At) as Base.
  destruct (qualified_status b G input pins a s Low High Layout eq_refl Away Base Exit)
    as (m & r & Count & Moves & Status & Exact).
  pose proof (exact_return b d target base size ip pp sp input pins u v w a s m r
    Low High Call Size Text Entry Dispatch Frame Count Moves Status Exact) as Why.
  destruct (route_reply b base size ip pp sp input pins d target s (W (1675062+b))
    (checkACount+k)%nat bits tail Low High Call Fits Layout Why Full)
    as (n & f & Length & Path & Total & Reply).
  exists k,s,tail,n,f. split; [exact Bound|]. split; [exact Run|]. split; [exact Full|].
  split; [exact Exit|]. split; [exact Frame|]. split; [exact (body_class _ _ _ _ _ _ Base Exit)|].
  split; [exact Why|]. split; [exact Length|]. split; [exact Path|]. split; [exact Total|].
  split; [exact Reply|]. exact (relative_order b d G base sp input pins target bits a k s tail n f
    Full Total Frame Why).
Qed.
End X64ActualAligned.
