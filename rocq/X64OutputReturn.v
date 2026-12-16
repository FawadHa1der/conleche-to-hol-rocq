(** Actual execution of the six return paths under explicit library return assumptions. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Proofs X64CallHoare
  X64SetupStoreBytes X64NumericDecode X64NumericExecution X64ExecutionBound X64DecodeRM
  X64DecodeChecker X64MainMoves X64PrintGuard X64OutputExecution X64OutputSteps X64OutputBytes
  X64OutputCalls X64OutputDispatch X64OutputPaths
  X64OutputReason X64OutputTagged X64OutputBoundary.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Proofs X64CallHoare
  X64SetupStoreBytes X64NumericDecode X64NumericExecution X64ExecutionBound X64DecodeRM
  X64DecodeChecker X64MainMoves X64PrintGuard X64OutputExecution X64OutputSteps X64OutputBytes
  X64OutputCalls X64OutputDispatch X64OutputPaths
  X64OutputReason X64OutputTagged X64OutputBoundary.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64OutputReturn.

Definition popData d v := setReg (setReg d RSP (add (regs d RSP) (W 8))) RCX (W v).
Definition retData d := setReg d RSP (add (regs d RSP) (W 8)).

Lemma pop_rcx b p k d v bits :
  p + 1 = k ->
  load 8 (dmem d) (regs d RSP) = Some v ->
  BytesAt (dmem d) (site b p) restoreAccept ->
  Step b p d bits k (popData d v) bits.
Proof.
  intros Width Read Code. refine (regular_step b p k d bits restoreAccept (Pop (Reg RCX))
    1 _ _ _ Width _ _ Code).
  - cbn [restoreAccept List.length]. lia.
  - intro. reflexivity.
  - intro. cbn [interp]. unfold readMem. rewrite Read,writeReg64. reflexivity.
Qed.

Lemma ret_caller b p d target bits :
  load 8 (dmem d) (regs d RSP) = Some (U target) ->
  BytesAt (dmem d) (site b p) returnAccept ->
  choose (outputExecute (State d (site b p))) bits = Some (State (retData d) target,bits).
Proof.
  intros Read Code.
  destruct (current_prefix 15 _ _ _ Code ltac:(cbn [returnAccept List.length]; lia))
    as [suffix Window].
  assert (Decode : numericDecode (site b p) (returnAccept ++ suffix) = Some (Ret,1%nat))
    by reflexivity.
  apply lift_step. unfold numericExecute. cbn [machine pc]. rewrite Window, Decode.
  cbn [interp]. unfold readMem. rewrite Read,W_U. reflexivity.
Qed.

Definition StackWords d target :=
  (exists v, load 8 (dmem d) (regs d RSP) = Some v) /\
  load 8 (dmem d) (add (regs d RSP) (W 8)) = Some (U target).

Lemma finish b d p q k target statusWord bits next rest :
  Step b p d bits q next rest -> q + 1 = k ->
  dmem next = dmem d -> regs next RSP = regs d RSP -> regs next RAX = W statusWord ->
  StackWords d target ->
  BytesAt (dmem d) (site b q) restoreAccept -> BytesAt (dmem d) (site b k) returnAccept ->
  exists out, drive outputExecute 3 (State d (site b p)) bits = Some (State out target,rest) /\
    regs out RAX = W statusWord /\
    regs out RSP = add (add (regs d RSP) (W 8)) (W 8) /\ dmem out = dmem d.
Proof.
  intros First Width Frame Stack Result [[v Read] Caller] Pop Ret.
  rewrite <- Frame in Pop, Ret, Read, Caller. rewrite <- Stack in Read, Caller.
  pose proof (pop_rcx b q k next v rest Width Read Pop) as Second.
  pose proof (ret_caller b k (popData next v) target rest Caller Ret) as Third.
  exists (retData (popData next v)). split.
  - unfold Step in First, Second. cbn [drive]. rewrite First,Second,Third. reflexivity.
  - split; [exact Result|]. split; [rewrite <- Stack;reflexivity|exact Frame].
Qed.

Lemma return_Accept b d target bits : Loaded (dmem d) b -> StackWords d target ->
  exists out, drive outputExecute 3 (State d (site b 1499875)) bits =
    Some (State out target,(skip bits)) /\
    regs out RAX = W 0 /\
    regs out RSP = add (add (regs d RSP) (W 8)) (W 8) /\ dmem out = dmem d.
Proof.
  intros Code Stack. exact (finish b d 1499875 1499877 1499878 target 0 bits _ _
    (clear_step b 1499875 1499877 d bits eq_refl (at_clearAccept _ _ Code)) eq_refl eq_refl eq_refl eq_refl Stack
    (at_restoreAccept _ _ Code) (at_returnAccept _ _ Code)).
Qed.

Lemma status_Reject b d bits : Loaded (dmem d) b ->
  Step b 1499985 d bits 1499990 (setReg d RAX (W 1)) bits.
Proof.
  intro Code. refine (extra_step b 1499985 1499990 d bits statusReject (Imm32 RAX 1) 5
    _ _ _ eq_refl _ _ _ (at_statusReject _ _ Code)).
  - cbn [statusReject List.length]. lia.
  - intro. reflexivity.
  - intro. reflexivity.
  - reflexivity.
Qed.

Lemma return_Reject b d target bits : Loaded (dmem d) b -> StackWords d target ->
  exists out, drive outputExecute 3 (State d (site b 1499985)) bits =
    Some (State out target,bits) /\
    regs out RAX = W 1 /\
    regs out RSP = add (add (regs d RSP) (W 8)) (W 8) /\ dmem out = dmem d.
Proof.
  intros Code Stack. exact (finish b d 1499985 1499990 1499991 target 1 bits _ _
    (status_Reject b d bits Code) eq_refl eq_refl eq_refl eq_refl Stack
    (at_restoreReject _ _ Code) (at_returnReject _ _ Code)).
Qed.

Lemma status_Decline b d bits : Loaded (dmem d) b ->
  Step b 1500006 d bits 1500011 (setReg d RAX (W 2)) bits.
Proof.
  intro Code. refine (extra_step b 1500006 1500011 d bits statusDecline (Imm32 RAX 2) 5
    _ _ _ eq_refl _ _ _ (at_statusDecline _ _ Code)).
  - cbn [statusDecline List.length]. lia.
  - intro. reflexivity.
  - intro. reflexivity.
  - reflexivity.
Qed.

Lemma return_Decline b d target bits : Loaded (dmem d) b -> StackWords d target ->
  exists out, drive outputExecute 3 (State d (site b 1500006)) bits =
    Some (State out target,bits) /\
    regs out RAX = W 2 /\
    regs out RSP = add (add (regs d RSP) (W 8)) (W 8) /\ dmem out = dmem d.
Proof.
  intros Code Stack. exact (finish b d 1500006 1500011 1500012 target 2 bits _ _
    (status_Decline b d bits Code) eq_refl eq_refl eq_refl eq_refl Stack
    (at_restoreDecline _ _ Code) (at_returnDecline _ _ Code)).
Qed.

Lemma status_Error b d bits : Loaded (dmem d) b ->
  Step b 1500027 d bits 1500032 (setReg d RAX (W 3)) bits.
Proof.
  intro Code. refine (extra_step b 1500027 1500032 d bits statusError (Imm32 RAX 3) 5
    _ _ _ eq_refl _ _ _ (at_statusError _ _ Code)).
  - cbn [statusError List.length]. lia.
  - intro. reflexivity.
  - intro. reflexivity.
  - reflexivity.
Qed.

Lemma return_Error b d target bits : Loaded (dmem d) b -> StackWords d target ->
  exists out, drive outputExecute 3 (State d (site b 1500027)) bits =
    Some (State out target,bits) /\
    regs out RAX = W 3 /\
    regs out RSP = add (add (regs d RSP) (W 8)) (W 8) /\ dmem out = dmem d.
Proof.
  intros Code Stack. exact (finish b d 1500027 1500032 1500033 target 3 bits _ _
    (status_Error b d bits Code) eq_refl eq_refl eq_refl eq_refl Stack
    (at_restoreError _ _ Code) (at_returnError _ _ Code)).
Qed.

Lemma jump_Ok b d bits : Loaded (dmem d) b -> Step b 1499858 d bits 1500027 d bits.
Proof.
  intro Code. pose proof (at_jumpOk _ _ Code) as Bytes.
  destruct (current_prefix 15 _ _ _ Bytes ltac:(cbn [jumpOk List.length]; lia))
    as [suffix Window].
  set (p := site b 1499858).
  assert (Target : numericTarget p (jumpOk ++ suffix) = add (offset p 5) (W 164))
    by reflexivity.
  assert (Decode : numericDecode p (jumpOk ++ suffix) = Some (Jump EmptyString,5%nat)).
  { change ((if X64Words.eqb (add (offset p 5) (W 164)) (add (offset p 5) (W 164))
      then Some (Jump EmptyString,5%nat) else None) = Some (Jump EmptyString,5%nat)).
    now rewrite X64Words.eqb_refl. }
  unfold Step. apply lift_step. unfold numericExecute. cbn [machine pc]. rewrite Window.
  fold p. rewrite Decode, Target. unfold p.
  rewrite (advance b 1499858 5 1499863 eq_refl), (relocate b 1499863 164 1500027 eq_refl).
  reflexivity.
Qed.

Lemma jump_Resource b d bits : Loaded (dmem d) b -> Step b 1499891 d bits 1500027 d bits.
Proof.
  intro Code. pose proof (at_jumpResource _ _ Code) as Bytes.
  destruct (current_prefix 15 _ _ _ Bytes ltac:(cbn [jumpResource List.length]; lia))
    as [suffix Window].
  set (p := site b 1499891).
  assert (Target : numericTarget p (jumpResource ++ suffix) = add (offset p 5) (W 131))
    by reflexivity.
  assert (Decode : numericDecode p (jumpResource ++ suffix) = Some (Jump EmptyString,5%nat)).
  { change ((if X64Words.eqb (add (offset p 5) (W 131)) (add (offset p 5) (W 131))
      then Some (Jump EmptyString,5%nat) else None) = Some (Jump EmptyString,5%nat)).
    now rewrite X64Words.eqb_refl. }
  unfold Step. apply lift_step. unfold numericExecute. cbn [machine pc]. rewrite Window.
  fold p. rewrite Decode, Target. unfold p.
  rewrite (advance b 1499891 5 1499896 eq_refl), (relocate b 1499896 131 1500027 eq_refl).
  reflexivity.
Qed.

(** The foreign call is outside outputExecute. At its return, execution
    resumes from the specific word pushed by that CALL. The code, a
    readable dummy slot and the main caller's own return word must remain
    available. No value is imposed on the result from puts or printf. *)
Definition LibraryReturn b out resumed target :=
  load 8 (dmem (machine out)) (regs (machine out) RSP) = Some (U (pc resumed)) /\
  regs (machine resumed) RSP = add (regs (machine out) RSP) (W 8) /\
  Loaded (dmem (machine resumed)) b /\ StackWords (machine resumed) target.

Theorem finish_output b d out resumed target bits :
  Output b d out -> LibraryReturn b out resumed target ->
  exists n e rest, (n <= 4)%nat /\
    drive outputExecute n resumed bits = Some (State e target,rest) /\
    regs e RAX = W (expectedStatus d) /\
    regs e RSP = add (add (regs d RSP) (W 8)) (W 8) /\ dmem e = dmem (machine resumed).
Proof.
  intros OutputOK. destruct (next_return b d out OutputOK) as [SP Ret].
  destruct resumed as [r p]. cbn [machine]. unfold LibraryReturn. cbn [machine pc].
  intros [Read [Stack [Code Words]]]. rewrite SP in Read,Stack.
  rewrite call_return_stack in Stack. rewrite Ret in Read.
  assert (PC : p = returnPoint b d).
  { apply U_injective. injection Read as Equal. now symmetry. }
  subst p. unfold returnPoint,expectedStatus. rewrite <- Stack.
  destruct (accepted (regs d RDI) (regs d RSI)).
  - destruct (return_Accept b r target bits Code Words) as (e & Run & Result).
    exists 3%nat,e,(skip bits). split; [lia|]. exact (conj Run Result).
  - destruct (X64Words.eqb (regs d RSI) (W 1)).
    + destruct (return_Error b r target bits Code Words) as (e & Run & Result).
      exists 4%nat,e,bits. split; [lia|]. split; [|exact Result].
      exact (link _ _ _ _ _ _ _ _ _ _ (jump_Resource b r bits Code) Run).
    + destruct (X64Words.eqb (regs d RSI) (W 0)).
      * destruct (return_Error b r target bits Code Words) as (e & Run & Result).
        exists 4%nat,e,bits. split; [lia|]. split; [|exact Result].
        exact (link _ _ _ _ _ _ _ _ _ _ (jump_Ok b r bits Code) Run).
      * unfold resumeAt. destruct (tag (regs d RDI) =? 2).
        -- destruct (return_Decline b r target bits Code Words) as (e & Run & Result).
           exists 3%nat,e,bits. split; [lia|]. exact (conj Run Result).
        -- destruct (tag (regs d RDI) =? 1).
           ++ destruct (return_Reject b r target bits Code Words) as (e & Run & Result).
              exists 3%nat,e,bits. split; [lia|]. exact (conj Run Result).
           ++ destruct (return_Error b r target bits Code Words) as (e & Run & Result).
              exists 3%nat,e,bits. split; [lia|]. exact (conj Run Result).
Qed.

End X64OutputReturn.
Print Assumptions X64OutputReturn.finish_output.
