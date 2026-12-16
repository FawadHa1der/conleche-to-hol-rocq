(** A live tagged return uses printf with the selected reason, separator and format. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Proofs X64CallHoare
  X64SetupStoreBytes X64NumericDecode X64NumericExecution X64ExecutionBound X64DecodeRM
  X64DecodeChecker X64MainMoves X64PrintGuard X64OutputExecution X64OutputSteps X64OutputBytes
  X64OutputCalls X64OutputDispatch X64OutputPaths
  X64OutputFrame X64OutputReason X64OutputTable.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Proofs X64CallHoare
  X64SetupStoreBytes X64NumericDecode X64NumericExecution X64ExecutionBound X64DecodeRM
  X64DecodeChecker X64MainMoves X64PrintGuard X64OutputExecution X64OutputSteps X64OutputBytes
  X64OutputCalls X64OutputDispatch X64OutputPaths
  X64OutputFrame X64OutputReason X64OutputTable.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64OutputTagged.

Definition separated b d bits :=
  let t := tested d RCX bits in
  let e := setReg t RCX (site b 4286) in
  let s := setReg e RSI (site b 11080) in
  setReg s RSI (if test CE (status s) then regs s RCX else regs s RSI).

Lemma separator_run b d bits : Loaded (dmem d) b ->
  drive outputExecute 4 (State d (site b 1499940)) bits =
    Some (State (separated b d bits) (site b 1499961),skip bits) /\
  regs (separated b d bits) RSI = site b (if U (regs d RCX) =? 0 then 4286 else 11080).
Proof.
  intro Code. set (t := tested d RCX bits).
  set (e := setReg t RCX (site b 4286)). set (s := setReg e RSI (site b 11080)).
  pose proof (run_testReason b d bits Code) as Test.
  pose proof (run_emptyPtr b t (skip bits) Code) as Empty.
  pose proof (run_separatorPtr b e (skip bits) Code) as Sep.
  assert (Select : Step b 1499957 s (skip bits) 1499961 (separated b d bits) (skip bits)).
  { refine (regular_step b 1499957 1499961 s (skip bits) selectSeparator
      (Cmov CE RSI (Reg RCX)) 4 _ _ _ eq_refl _ _ (at_selectSeparator _ _ Code)).
    - cbn [selectSeparator List.length]. lia.
    - intro. reflexivity.
    - intro. cbn [interp]. rewrite readReg64. reflexivity. }
  split.
  - unfold Step in Test,Empty,Sep,Select. cbn [drive].
    rewrite Test. fold t. rewrite Empty. fold e. rewrite Sep. fold s. rewrite Select. reflexivity.
  - change ((if U (regs d RCX) =? 0 then site b 4286 else site b 11080) =
      site b (if U (regs d RCX) =? 0 then 4286 else 11080)).
    destruct (U (regs d RCX) =? 0); reflexivity.
Qed.

Definition formatOf cls := if cls =? 2 then 10259 else if cls =? 1 then 4051 else 4241.
Definition resumeAt cls := if cls =? 2 then 1500006 else if cls =? 1 then 1499985 else 1500027.

Lemma small_equal d z cls :
  regs d RAX = W cls -> 0 <= cls < 4 -> 0 <= z < 4 ->
  test CE (status (smallCmp d z)) = (cls =? z).
Proof.
  intros Arg Class Immediate.
  change ((lo32 (lo32 (U (regs d RAX)) - lo32 z) =? 0) = (cls =? z)).
  rewrite Arg, U_W, Z.mod_small by (unfold wordModulus; lia). unfold lo32.
  rewrite (Z.mod_small cls) by lia. rewrite (Z.mod_small z) by lia.
  apply Bool.eq_true_iff_eq. rewrite !Z.eqb_eq. split.
  - intro Zero. apply Z.mod_divide in Zero; [|lia]. destruct Zero as [k Eq]. lia.
  - intro Equal. rewrite Equal, Z.sub_diag. reflexivity.
Qed.

Lemma small_not d z cls :
  regs d RAX = W cls -> 0 <= cls < 4 -> 0 <= z < 4 ->
  test CNE (status (smallCmp d z)) = negb (cls =? z).
Proof. intros Arg Class Immediate. exact (f_equal negb (small_equal _ _ _ Arg Class Immediate)). Qed.

Lemma choose_format b d bits cls :
  Loaded (dmem d) b -> Ready d -> regs d RAX = W cls -> 0 <= cls < 4 ->
  exists n after, (n <= 7)%nat /\ drive outputExecute n (State d (site b 1499961)) bits =
     Some (after,skip bits) /\
    OutputAt b 2633456 (resumeAt cls) (formatOf cls) d after /\
    regs (machine after) RSI = regs d RSI /\ regs (machine after) RDX = regs d RDX /\
    regs (machine after) RAX = W 0.
Proof.
  intros Code Slot Class Bound.
  pose proof (run_compareDecline b d bits Code) as Cmp.
  pose proof (run_branchDecline b (smallCmp d 2) bits Code) as Branch.
  rewrite (small_equal d 2 cls Class Bound ltac:(lia)) in Branch.
  unfold formatOf, resumeAt. destruct (cls =? 2) eqn:Two.
  - pose proof (send_Decline b (smallCmp d 2) bits Code Slot) as Send.
    exists 5%nat. eexists. split; [lia|]. split.
    + exact (link _ _ _ _ _ _ _ _ _ _ Cmp (link _ _ _ _ _ _ _ _ _ _ Branch Send)).
    + split; [apply output_at;reflexivity|]. split; [reflexivity|split;reflexivity].
  - set (e := smallCmp d 2).
    pose proof (run_compareReject b e bits Code) as Cmp1.
    pose proof (run_branchError b (smallCmp e 1) bits Code) as Branch1.
    rewrite (small_not e 1 cls Class Bound ltac:(lia)) in Branch1.
    destruct (cls =? 1) eqn:One.
    + pose proof (send_Reject b (smallCmp e 1) bits Code Slot) as Send.
      exists 7%nat. eexists. split; [lia|]. split.
      * exact (link _ _ _ _ _ _ _ _ _ _ Cmp (link _ _ _ _ _ _ _ _ _ _ Branch
          (link _ _ _ _ _ _ _ _ _ _ Cmp1 (link _ _ _ _ _ _ _ _ _ _ Branch1 Send)))).
      * split; [apply output_at;reflexivity|]. split; [reflexivity|split;reflexivity].
    + pose proof (send_Error b (smallCmp e 1) bits Code Slot) as Send.
      exists 7%nat. eexists. split; [lia|]. split.
      * exact (link _ _ _ _ _ _ _ _ _ _ Cmp (link _ _ _ _ _ _ _ _ _ _ Branch
          (link _ _ _ _ _ _ _ _ _ _ Cmp1 (link _ _ _ _ _ _ _ _ _ _ Branch1 Send)))).
      * split; [apply output_at;reflexivity|]. split; [reflexivity|split;reflexivity].
Qed.

Definition TaggedOutput b d after :=
  let x := regs d RDI in
  OutputAt b 2633456 (resumeAt (tag x)) (formatOf (tag x)) d after /\
  regs (machine after) RAX = W 0 /\
  regs (machine after) RSI = site b (if why x =? 0 then 4286 else 11080) /\
  Message (dmem d) b x (regs (machine after) RDX).

Local Opaque W U add sub site outputExecute choose.
Theorem tagged_output f b d bits :
  Loaded (dmem d) b -> Ready d -> ImageAt f b (dmem d) ->
  accepted (regs d RDI) (regs d RSI) = false -> regs d RSI <> W 1 -> regs d RSI <> W 0 ->
  exists n after, (n <= 25)%nat /\
    drive outputExecute n (State d (destination b (regs d RDI) (regs d RSI))) bits =
      Some (after,skip (skip (skip (skip (skip (skip bits)))))) /\ TaggedOutput b d after.
Proof.
  intros Code Slot Image NotAccept Live Tagged.
  pose proof (tagged_entry b d bits Code NotAccept Live Tagged) as Entry.
  set (t := otherStart d bits). set (ix := indexed t (skip bits)).
  set (rest := skip (skip (skip (skip bits)))).
  destruct (index_run b t (skip bits) Code) as [Index [Class Reason]].
  destruct (message_run f b ix rest (regs d RDI) Code Image Reason)
    as (m & u & Bound & Msg & Mem & SP & AX & CX & MessageOK).
  assert (Text : Loaded (dmem u) b) by (rewrite Mem;exact Code).
  assert (Space : Ready u) by (unfold Ready,callSP;rewrite Mem,SP;exact Slot).
  destruct (separator_run b u rest Text) as [Sep Separator].
  rewrite CX in Separator. change (U (regs ix RCX) = why (regs d RDI)) in Reason.
  rewrite Reason in Separator.
  assert (Range : 0 <= tag (regs d RDI) < 4).
  { unfold tag. apply Z.mod_pos_bound. lia. }
  destruct (choose_format b (separated b u rest) (skip rest) (tag (regs d RDI))
    Text Space (eq_trans AX Class) Range)
    as (n & after & Length & Send & Output & Arg & Ptr & Zero).
  exists (4+6+m+4+n)%nat,after. split; [lia|]. split.
  - pose proof (drive_more _ _ _ _ _ _ _ _ _ Entry Index) as Reach.
    pose proof (drive_more _ _ _ _ _ _ _ _ _ Reach Msg) as Read.
    pose proof (drive_more _ _ _ _ _ _ _ _ _ Read Sep) as Format.
    exact (drive_more _ _ _ _ _ _ _ _ _ Format Send).
  - unfold TaggedOutput. cbn beta iota zeta. split.
    + unfold OutputAt in Output |- *. unfold callSP in Output |- *.
      change (regs (separated b u rest) RSP) with (regs u RSP) in Output.
      change (dmem (separated b u rest)) with (dmem u) in Output.
      rewrite SP, Mem in Output. exact Output.
    + split; [exact Zero|]. split; [exact (eq_trans Arg Separator)|].
      rewrite Ptr. exact MessageOK.
Qed.

End X64OutputTagged.
Print Assumptions X64OutputTagged.tagged_output.
