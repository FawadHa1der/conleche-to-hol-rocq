(** For the concrete argv[1] "a", the first compared byte is already
    greater than '-'. The three foreign responses below change only RAX
    and the PC. The RET and all intervening main instructions are driven
    on the original memory. The descriptor and failed fstat are models. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare
  X64SetupStoreBytes X64ELFMapping X64ExecutionBound X64NumericExecution
  X64OutputExecution X64OutputSteps X64OutputFrame X64OutputReturn X64OutputBytes
  X64MainMoves X64PrintGuard X64MainPrologue X64MainArgv X64MainTest32 X64MainArgvBranch
  X64MainArgvReturn X64MainCompareBytes X64MainDec32 X64MainStrtol X64MainOpen
  X64MainStrtolReturn X64MainFstat X64MainOpenReturn X64MainMapRoute X64MainMapDecode
  X64MainCloseDecode X64MainReadNop X64MainReadWitness X64MainJointFrame
  X64MainJointWitness X64MainEntryMemory X64MainEntryUpper X64MainBootFrame
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLELFBootImage AguaLELFBufferedExecution.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64CallHoare
  X64SetupStoreBytes X64ELFMapping X64ExecutionBound X64NumericExecution
  X64OutputExecution X64OutputSteps X64OutputFrame X64OutputReturn X64OutputBytes
  X64MainMoves X64PrintGuard X64MainPrologue X64MainArgv X64MainTest32 X64MainArgvBranch
  X64MainArgvReturn X64MainCompareBytes X64MainDec32 X64MainStrtol X64MainOpen
  X64MainStrtolReturn X64MainFstat X64MainOpenReturn X64MainMapRoute X64MainMapDecode
  X64MainCloseDecode X64MainReadNop X64MainReadWitness X64MainJointFrame
  X64MainJointWitness X64MainEntryMemory X64MainEntryUpper X64MainBootFrame
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLELFBootImage AguaLELFBufferedExecution.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFBootCalls.

Definition reply b sent result := State (setReg sent RAX result) (site b 1499878).
Definition afterCompare (bits : Bits) := skip (skip (skip (skip bits))).
Definition afterOpen (bits : Bits) := skip (afterCompare bits).
Definition afterStat (bits : Bits) := skip (afterOpen bits).

Local Opaque U W load store numericExecute testExecute argvExecute readExecute origin.
Lemma argv_read n s bits result :
  drive argvExecute n s bits = Some result -> drive readExecute n s bits = Some result.
Proof. intro Run. apply lift_close, lift_map, lift_argv. exact Run. Qed.

Lemma modeled_ret f b sent result :
  FileAt f 1495782 returnAccept -> ImageAt f b (dmem sent) ->
  RetFrame b sent (setReg sent RAX result) (site b 1499878).
Proof.
  intros File Image. split; [exact (fresh_ret f b _ File Image)|].
  split; [reflexivity|]. split; intros; reflexivity.
Qed.

Lemma low_result d x : 0 <= x < 4294967296 -> low (setReg d RAX (W x)) RAX = x.
Proof. intro Fit. exact (low_word _ Fit). Qed.

Lemma compare_a b sp sent :
  regs sent RDI = filename sp -> regs sent RSI = site b 3764 ->
  Name sp (dmem sent) -> JobsAt (dmem sent) b ->
  ComparisonResult sent (setReg sent RAX (W 1)).
Proof.
  intros Path Jobs [A _] Bytes. exists Gt. split.
  - pose proof (Bytes O (B 45) eq_refl) as Dash. rewrite offset_zero in Dash.
    rewrite Path,Jobs. cbn [compareN]. rewrite A,Dash. reflexivity.
  - rewrite low_result by lia. split; discriminate.
Qed.

Definition ToOpen f b sp after bits opened :=
  let sent := X64MainArgvReturn.comparison b after (filename sp) in
  drive readExecute 9 (State after (setupPC b)) bits =
    Some (State sent (site b 2633280),bits) /\
  regs sent RDI = filename sp /\ regs sent RSI = site b 3764 /\ regs sent RDX = W 7 /\
  JobsAt (dmem sent) b /\ Name sp (dmem sent) /\
  ComparisonResult sent (setReg sent RAX (W 1)) /\
  drive readExecute 11 (reply b sent (W 1)) bits =
    Some (State opened (site b 2633312),afterCompare bits) /\
  OpenRequest f b sp (W 0) (filename sp) opened /\ Name sp (dmem opened) /\
  (exists v, load 8 (dmem opened) (AguaLPhysicalLayout.address (sp+40)) = Some v) /\
  X64MainBootFrame.Kept sp (dmem after) (dmem opened).

(** Use register preservation before applying the route. Unifying
    the two memory projections directly evaluates the startup stores
    inside [comparison] at every use of the route. *)
Lemma reply_memory sent v : dmem (setReg sent RAX v) = dmem sent.
Proof. reflexivity. Qed.

Lemma open_request f b value sp input d target after bits :
  InitialCode f -> FileAt f 1495782 returnAccept ->
  StackRoom b sp -> Wide sp -> Prepared f b value sp input d target after ->
  exists opened, ToOpen f b sp after bits opened.
Proof.
  intros (Jobs & _ & Args & Option & File & _) Ret (Low & Above & Limit) Fit
    (SP & Count & Argv & Read & A & Ready & Free & Image & _).
  assert (Slot : callSP after = AguaLPhysicalLayout.address sp) by exact (stack_slot _ _ SP).
  assert (Path : load 8 (dmem after) (offset (regs after RSI) 8) = Some (U (filename sp))).
  { rewrite Argv, address_offset. replace (sp+400+8)%nat with (sp+408)%nat by lia. exact Read. }
  set (sent := X64MainArgvReturn.comparison b after (filename sp)).
  destruct (X64MainArgvReturn.dispatch f b sp after (filename sp) bits Low Above
    ltac:(lia) Image Args Jobs Option ltac:(lia) Path Slot Ready)
    as (Begin & Ptr & Pattern & Width & Literal & Loaded & Next).
  assert (Push : dmem sent = store 8 (dmem after) (AguaLPhysicalLayout.address sp) (U (site b 1498311))).
  { rewrite <- Slot. reflexivity. }
  assert (Kept : X64MainBootFrame.Kept sp (dmem after) (dmem sent)).
  { rewrite Push. apply local_kept; [exact Fit|lia]. }
  pose proof (kept_name _ _ _ Kept A) as Text.
  pose proof (result_frame b sent _ (W 1) (fresh_ret _ _ _ Ret Loaded)) as Compare.
  assert (Missed : low (setReg sent RAX (W 1)) RAX <> 0).
  { rewrite low_result by lia. discriminate. }
  pose proof (proj1 (Next _ _ Compare) Missed) as Miss.
  pose proof (without_option f b sp after (filename sp) _ _ bits Low Above
    ltac:(lia) Slot File Miss) as Route.
  rewrite reply_memory in Route.
  assert (Again : load 8 (dmem sent) (offset (regs after RSI) 8) = Some (U (filename sp))).
  { rewrite <- Path. apply load_ext. intros i I.
    rewrite Argv, !address_offset. apply Kept. lia. }
  destruct (proj2 Route Count (filename sp) Again) as (opened & Run & Request & Stored).
  assert (Saved : X64MainBootFrame.Kept sp (dmem after) (dmem opened)).
  { rewrite Stored. apply (kept_trans sp _ (dmem sent) _); [exact Kept|].
    apply local_kept; [exact Fit|lia]. }
  exists opened. split; [exact (argv_read _ _ _ _ (lift_test _ _ _ _ Begin))|].
  split; [exact Ptr|]. split; [exact Pattern|]. split; [exact Width|].
  split; [exact Literal|]. split; [exact Text|].
  split; [exact (compare_a b sp sent Ptr Pattern Text Literal)|].
  split; [exact (argv_read _ _ _ _ Run)|]. split; [exact Request|].
  split; [exact (kept_name _ _ _ Saved A)|]. split; [|exact Saved].
  rewrite Stored,Push.
  change (exists v, load 8 (seed (seed (dmem after) sp (site b 1498311)) sp
    (site b 1498378)) (AguaLPhysicalLayout.address (sp+40)) = Some v).
  repeat rewrite (seed_local sp) by lia. exact Free.
Qed.

Definition StatPath f b sp bits opened fallback :=
  exists stat,
    drive readExecute 8 (reply b opened (W 3)) (afterCompare bits) =
      Some (State stat (site b 2633328),afterOpen bits) /\
    FstatRequest f b sp (W 0) (filename sp) (W 3) stat /\
    drive readExecute 3 (reply b stat (W (-1))) (afterOpen bits) =
      Some (State fallback (site b 1498498),afterStat bits) /\
    Fallback f b sp (W 0) (filename sp) (W 3) (dmem fallback) fallback /\
    X64MainBootFrame.Kept sp (dmem opened) (dmem fallback).

Lemma stat_path f b sp bits after opened :
  FileAt f 1494282 statText -> FileAt f 1495782 returnAccept ->
  StackRoom b sp -> Wide sp -> ToOpen f b sp after bits opened ->
  exists fallback, StatPath f b sp bits opened fallback.
Proof.
  intros File Ret (Low & Above & Limit) Fit (_ & _ & _ & _ & _ & _ & _ & _ & Req & _ & Slot & _).
  assert (Frame : OpenFrame b opened (setReg opened RAX (W 3)) (site b 1499878)).
  { destruct Req as (_ & _ & _ & _ & _ & _ & _ & Image).
    split; [exact (modeled_ret _ _ _ _ Ret Image)|]. split; reflexivity. }
  set (out := setReg opened RAX (W 3)).
  assert (OK : 0 <= sign32 (low out RAX)).
  { unfold out. rewrite low_result by lia. change (0 <= 3). lia. }
  destruct (proj2 (open_return f b sp (W 0) (filename sp) opened out _ (afterCompare bits)
    Low Above ltac:(lia) File Req Frame) OK Slot) as (stat & Run & Sent & Stored).
  assert (Desc : fd out = W 3) by (unfold out,fd; rewrite low_result by lia; reflexivity).
  rewrite Desc in Sent.
  assert (Return : FstatFrame b sp stat (setReg stat RAX (W (-1))) (site b 1499878)).
  { destruct Sent as (_ & _ & _ & _ & _ & _ & _ & Image).
    split; [exact (modeled_ret _ _ _ _ Ret Image)|]. split; [reflexivity|]. split; reflexivity. }
  destruct (stat_return f b sp (W 0) (filename sp) (W 3) stat _ _ (afterOpen bits)
    File Sent Return) as (End & BP & Path & Stack & Jobs & Mem & Image & Free).
  assert (Failed : low (setReg stat RAX (W (-1))) RAX = 4294967295).
  { change (lo32 (U (W (-1))) = 4294967295). rewrite U_W. reflexivity. }
  rewrite Failed in End.
  exists (testedResult (retData (setReg stat RAX (W (-1)))) (afterOpen bits)),stat.
  split; [exact (argv_read _ _ _ _ Run)|]. split; [exact Sent|].
  split; [exact (argv_read _ _ _ _ End)|]. split.
  - exact (conj BP (conj Path (conj Stack (conj Jobs (conj eq_refl (conj Image Free)))))).
  - rewrite Mem. change (X64MainBootFrame.Kept sp (dmem opened) (dmem stat)).
    rewrite Stored. unfold afterStores.
    change (X64MainBootFrame.Kept sp (dmem opened)
      (store 8 (store 8 (dmem opened) (AguaLPhysicalLayout.address (sp+40)) (U (W 0)))
        (AguaLPhysicalLayout.address sp) (U (site b 1498405)))).
    apply (kept_trans sp _ (store 8 (dmem opened) (AguaLPhysicalLayout.address (sp+40)) (U (W 0))) _).
    + apply local_kept; [exact Fit|lia].
    + apply local_kept; [exact Fit|lia].
Qed.

Definition Prefix f b value sp input d target bits fallback :=
  exists after opened,
    drive readExecute 7 (State (launch f b value sp input d) (mainPC b)) bits =
      Some (State after (setupPC b),bits) /\
    Prepared f b value sp input d target after /\
    ToOpen f b sp after bits opened /\
    StatPath f b sp bits opened fallback.

Theorem to_fallback f text b value sp input d target bits :
  CheckerFile f text -> InitialCode f -> FileRanges f -> Reserve b sp input ->
  Wide sp -> ArgumentsAt sp target d ->
  exists fallback, Prefix f b value sp input d target bits fallback /\
    Fallback f b sp (W 0) (filename sp) (W 3) (dmem fallback) fallback /\
    CallerWords sp (regs d) target (dmem fallback) /\
    (forall x, (x < sp)%nat ->
      dmem fallback (AguaLPhysicalLayout.address x) = origin f b value sp input (dmem d) (AguaLPhysicalLayout.address x)).
Proof.
  intros Binary Code (_ & _ & _ & Ret) Room Fit Args.
  destruct (X64MainBootFrame.start f text b value sp input d target bits
    Binary (proj1 (proj2 Code)) Room Fit Args) as (after & Run & Setup).
  destruct (open_request _ _ _ _ _ _ _ _ bits Code Ret (proj1 Room) Fit Setup)
    as [opened Open].
  destruct (stat_path _ _ _ _ _ _ (proj2 (proj2 (proj2 (proj2 (proj2 Code))))) Ret
    (proj1 Room) Fit Open) as [fallback Stat].
  exists fallback. split.
  - exists after,opened. exact (conj (lift_numeric _ _ _ _ Run) (conj Setup (conj Open Stat))).
  - destruct Setup as (_ & _ & _ & _ & _ & _ & _ & _ & Words & Below).
    destruct Open as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hold).
    destruct Stat as (stat & _ & _ & _ & Final & Keep).
    pose proof (kept_trans _ _ _ _ Hold Keep) as Frame.
    split; [exact Final|]. split; [exact (kept_caller _ _ _ _ _ Frame Words)|].
    intros x X. rewrite Frame by lia. exact (Below x X).
Qed.

End AguaLELFBootCalls.
Print Assumptions AguaLELFBootCalls.open_request AguaLELFBootCalls.stat_path
  AguaLELFBootCalls.to_fallback.
