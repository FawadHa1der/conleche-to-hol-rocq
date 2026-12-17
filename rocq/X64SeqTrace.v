(** Continue the exact compiler-selected reply on its residual flag
    stream. Compare the resulting execution with the earlier ABI run.
    Neither stream equality by extensionality nor freshness of the
    caller's return address is used. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64SetupStoreBytes X64ExecutionBound X64NumericExecution
  X64MainMoves X64StoreNumericSplit X64TextImage X64InternalImage
  X64CheckerSetup X64DriverRomBlock X64DriverNumericCheckA X64DriverNumericOrder
  X64ReplyRows X64ActualOwnership X64ActualCheckA X64ActualSource
  X64ActualStatus X64ActualReply X64ActualAligned X64ReplyAgreement
  X64SeqReturn X64SeqDomain AguaLPhysicalLayout AguaLStatementPost
  AguaLAbiLayout AguaLCheckerGuarded AguaLCheckerImage
  AguaLNumericChecker AguaLCheckerABIResult
  AguaCheckerTable.
Import ListNotations X64Words X64 X64SetupStoreBytes X64ExecutionBound X64NumericExecution
  X64MainMoves X64StoreNumericSplit X64TextImage X64InternalImage
  X64CheckerSetup X64DriverRomBlock X64DriverNumericCheckA X64DriverNumericOrder
  X64ReplyRows X64ActualOwnership X64ActualCheckA X64ActualSource
  X64ActualStatus X64ActualReply X64ActualAligned X64ReplyAgreement
  X64SeqReturn X64SeqDomain AguaLPhysicalLayout AguaLStatementPost
  AguaLAbiLayout AguaLCheckerGuarded AguaLCheckerImage
  AguaLNumericChecker AguaLCheckerABIResult.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64SeqTrace.

Lemma drive_zero s bits : drive numericExecute O s bits = Some (s,bits).
Proof. reflexivity. Qed.

Local Opaque drive numericExecute checkerTable checkerText checkACount
  BodyExit Classified Precise Routed.

(** An unmapped return address is sufficient for every completed numeric
    prefix on this stream to be a prefix of the observed return. *)
Lemma absent_last n start bits t tail :
  drive numericExecute n start bits = Some (t,tail) ->
  dmem (machine start) (pc t) = None ->
  forall i z zs, drive numericExecute i start bits = Some (z,zs) ->
    Remaining i z zs n t tail.
Proof.
  intros Run Missing i z zs Prefix.
  pose proof (drive_absent _ _ _ _ _ _ Run Missing) as Unmapped.
  destruct (order_two _ _ _ _ _ _ _ _ Prefix Run)
    as [[_ [k [Count Suffix]]]|[[Same [States Flags]]|[_ [k [_ Extra]]]]].
  - exists (Datatypes.S k). exact (conj Count Suffix).
  - subst z zs i. exists O. split; [now rewrite Nat.add_0_r|apply drive_zero].
  - rewrite (drive_stuck k t tail Unmapped) in Extra. discriminate.
Qed.

Definition EndsAt b d target base size ip pp sp input pins bits steps terminal rest n f tail :=
  exists limit,
    (forall flags, exists k u us, (k <= limit)%nat /\
       drive numericExecute k f flags = Some (u,us) /\
       CheckerReturn b base size ip pp sp input pins d target u /\
       DriverOutcome d target input pins u) /\
    exists r t ts, (r <= limit)%nat /\
      drive numericExecute r f tail = Some (t,ts) /\
      drive numericExecute (n+r) (currentStart b d) bits = Some (t,ts) /\
      CheckerReturn b base size ip pp sp input pins d target t /\
      DriverOutcome d target input pins t /\
      ReplyAgreement base ip pp input pins t terminal /\
      Ordered (n+r)%nat t ts steps terminal rest /\
      (dmem d target = None ->
        (n+r)%nat = steps /\ t = terminal /\ ts = rest /\
        forall i z zs, drive numericExecute i (currentStart b d) bits = Some (z,zs) ->
          Remaining i z zs (n+r) t ts).

Theorem finish_path b d target base size ip pp sp input pins extra bits steps terminal rest n f tail :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  2633170+b < wordModulus ->
  BytesAt (dmem d) (W (1500476+b)) checkerText ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  drive numericExecute steps (currentStart b d) bits = Some (terminal,rest) ->
  CheckerReturn b base size ip pp sp input pins d target terminal ->
  drive numericExecute n (currentStart b d) bits = Some (f,tail) ->
  Routed b base size ip pp sp input pins d target f ->
  EndsAt b d target base size ip pp sp input pins bits steps terminal rest n f tail.
Proof.
  intros (Call & Size & Input & Pins & [Low _] & _) High Bytes Text First Return Prefix Reply.
  assert (Need : (drvNeed checkerTable <= size)%nat).
  { apply Nat2Z.inj_le. rewrite checker_entry_size. exact Size. }
  pose proof (routed_return b base size ip pp sp input pins d target f
    Low High (text_loaded _ _ _ Bytes) (text_apart _ _ _ _ _ _ _ _ _ Text)
    Call (conj Need (conj Input Pins)) (drive_keeps _ _ _ _ _ Prefix) Reply) as Complete.
  destruct (terminates_execution _ _ _ Complete) as [limit Result].
  exists limit. split; [exact Result|].
  destruct (Result tail) as (r & t & ts & Count & Run & Final & Outcome).
  pose proof (drive_more _ n r _ _ _ _ _ _ Prefix Run) as AllSteps.
  pose proof (reply_agreement b base size ip pp sp input pins d target t terminal
    Final Return) as Same.
  exists r,t,ts. split; [exact Count|]. split; [exact Run|]. split; [exact AllSteps|].
  split; [exact Final|]. split; [exact Outcome|]. split; [exact Same|].
  split; [exact (order_two _ _ _ _ _ _ _ _ AllSteps First)|].
  intro Missing.
  assert (Last : dmem (machine (currentStart b d)) (pc t) = None).
  { rewrite (proj1 Outcome). exact Missing. }
  destruct (unique_return _ _ _ _ _ _ _ _ AllSteps First
    (@ra_pc _ _ _ _ _ _ _ Same) Last) as [Time [States Flags]].
  split; [exact Time|]. split; [exact States|]. split; [exact Flags|].
  exact (absent_last _ _ _ _ _ AllSteps Last).
Qed.

Definition Completed b d target base size ip pp sp input pins bits steps terminal rest a mid :=
  let G := abiLayout checkerTable base ip (List.length input) pp (List.length pins) in
  exists k s tail n f,
    drive numericExecute k a mid = Some (s,tail) /\
    drive numericExecute (checkACount+k) (currentStart b d) bits = Some (s,tail) /\
    BodyExit b G input pins a s /\
    GPost G (stackHigh G) (machine a) (machine s) /\
    Classified b G input pins s /\
    Precise b G base sp input pins d target s /\
    (21 <= n <= 33)%nat /\ Direct n s f /\
    drive numericExecute (checkACount+k+n) (currentStart b d) bits = Some (f,tail) /\
    Routed b base size ip pp sp input pins d target f /\
    Relative b d G base sp input pins target bits a k s tail n f /\
    EndsAt b d target base size ip pp sp input pins bits steps terminal rest
      (checkACount+k+n) f tail.

Theorem finish_aligned b d target base size ip pp sp input pins extra bits steps terminal rest a mid :
  ReaderInputs b d target base size ip pp sp input pins extra ->
  2633170+b < wordModulus ->
  BytesAt (dmem d) (W (1500476+b)) checkerText ->
  TextApart (1500476+b) (List.length checkerText)
    base size ip (List.length input) pp (List.length pins) sp ->
  drive numericExecute steps (currentStart b d) bits = Some (terminal,rest) ->
  CheckerReturn b base size ip pp sp input pins d target terminal ->
  AlignedReply b d target base size ip pp sp input pins bits a mid ->
  Completed b d target base size ip pp sp input pins bits steps terminal rest a mid.
Proof.
  intros Inputs High Bytes Text First Return
    (limit & _ & k & s & tail & n & f & _ & Body & Prefix & Exit & Frame &
      Case & Why & Count & Path & Full & Reply & Compare).
  exists k,s,tail,n,f. split; [exact Body|]. split; [exact Prefix|]. split; [exact Exit|].
  split; [exact Frame|]. split; [exact Case|]. split; [exact Why|].
  split; [exact Count|]. split; [exact Path|]. split; [exact Full|].
  split; [exact Reply|]. split; [exact Compare|].
  exact (finish_path b d target base size ip pp sp input pins extra bits steps terminal rest
    (checkACount+k+n)%nat f tail Inputs High Bytes Text First Return Full Reply).
Qed.
End X64SeqTrace.
