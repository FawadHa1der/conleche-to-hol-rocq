(** Main after open. TEST EAX followed by JS inspects the low dword.
    A successful descriptor is zero extended, saved in EBP and copied
    to EDI. The second fstat argument is the local object at RSP+40. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Proofs X64CallHoare
  X64SetupStoreBytes X64NumericDecode X64ExecutionBound X64MainMoves X64PrintGuard
  X64ELFMapping X64OutputExecution X64OutputSteps X64OutputFrame X64OutputCalls
  X64MainTest32 X64MainDec32.
Import ListNotations X64Words X64 X64Memory X64Proofs X64CallHoare
  X64SetupStoreBytes X64NumericDecode X64ExecutionBound X64MainMoves X64PrintGuard
  X64ELFMapping X64OutputExecution X64OutputSteps X64OutputFrame X64OutputCalls
  X64MainTest32 X64MainDec32.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainFstat.

Definition testOpen := [B 133; B 192].
Definition openError := [B 15; B 136; B 5; B 5; B 0; B 0].
Definition saveFd := [B 137; B 197].
Definition spillJobs := [B 72; B 137; B 92; B 36; B 32].
Definition bufferPtr := [B 72; B 141; B 116; B 36; B 40].
Definition passFd := [B 137; B 199].
Definition statDisp := [B 75; B 81; B 17; B 0].
Definition testStat := [B 133; B 192].
Definition statError := [B 117; B 89].
Definition statText := testOpen ++ openError ++ saveFd ++ spillJobs ++ bufferPtr ++
  passFd ++ (B 232 :: statDisp) ++ testStat ++ statError.
Definition StatAt m b := BytesAt m (site b 1498378) statText.

Lemma stat_size : Z.of_nat (List.length statText) = 31.
Proof. reflexivity. Qed.

Lemma stat_loaded f b m :
  ImageAt f b m -> FileAt f 1494282 statText -> StatAt m b.
Proof.
  intros Image Code. refine (to_bytes f b m 1498378 1494282 statText Image Code _).
  intros i Bound. pose proof stat_size. unfold Offsets. lia.
Qed.

Definition fd d := W (low d RAX).
Definition testedResult d (bits : Bits) := tested32 d RAX (bits 0%nat).
Definition jobsWord d := offset (regs d RSP) 32.
Definition buffer d := offset (regs d RSP) 40.
Definition spill d := setMem d (store 8 (dmem d) (jobsWord d) (U (regs d RBX))).
Definition prepared d := spill (setReg d RBP (fd d)).
Definition statArgs d := setReg (setReg d RSI (buffer d)) RDI (fd d).
Definition statCall b d := callState (statArgs d) (site b 1498405).

Local Opaque W U load store argvExecute.

Theorem open_branch b d bits :
  StatAt (dmem d) b ->
  drive argvExecute 2 (State d (site b 1498378)) bits =
    Some (State (testedResult d bits)
      (site b (if sign32 (low d RAX) <? 0 then 1499671 else 1498386)),skip bits).
Proof.
  intro Code.
  pose proof (test32_step b 1498378 1498380 d bits (B 192) RAX eq_refl
    ltac:(intro; reflexivity) (subbytes _ b 1498378 statText 0 testOpen eq_refl Code)) as Check.
  pose proof (near_step b 1498380 1498386 1499671 1285 (testedResult d bits) (skip bits)
    (B 136) [B 5; B 5; B 0; B 0] CS eq_refl eq_refl eq_refl eq_refl eq_refl
    (subbytes _ b 1498378 statText 2 openError eq_refl Code)) as Branch.
  unfold testedResult in Branch. rewrite test_sign in Branch.
  apply lift_test. exact (X64MainMoves.drive_more testExecute 1 1 _ _ _ _ _ _ Check
    (single _ _ _ _ _ _ _ Branch)).
Qed.

Lemma fd_copy b a k d bits xs r :
  (List.length xs <= 15)%nat -> a+2 = k ->
  (forall suffix, numericDecode (site b a) (xs ++ suffix) =
    Some (Mov32 (Reg r) (Reg RAX),2%nat)) ->
  BytesAt (dmem d) (site b a) xs ->
  Step b a d bits k (setReg d r (fd d)) bits.
Proof.
  intros Width Next Decode Code.
  refine (regular_step b a k d bits xs _ 2 _ _ Width Next Decode _ Code).
  intro. cbn [interp readRM]. rewrite writeReg32_zero_extends.
  change (2 ^ (8 * Z.of_nat 4)) with 4294967296.
  pose proof (low_word _ (low_range d RAX)) as Same.
  unfold low, lo32 in Same. rewrite Same. reflexivity.
Qed.

Lemma spill_step b d bits :
  (exists x, load 8 (dmem d) (jobsWord d) = Some x) ->
  BytesAt (dmem d) (site b 1498388) spillJobs ->
  Step b 1498388 d bits 1498393 (spill d) bits.
Proof.
  intros [x Read] Code.
  refine (regular_step b 1498388 1498393 d bits spillJobs
    (Mov64 (Mem (Addr RSP None 32)) (RM (Reg RBX))) 5 _ _ _ eq_refl _ _ Code).
  - cbn [spillJobs List.length]. lia.
  - intro. reflexivity.
  - intro. cbn [interp readOp]. rewrite readReg64. cbn [writeRM]. unfold writeMem.
    assert (At : addr d (Addr RSP None 32) = jobsWord d).
    { unfold addr, jobsWord, offset. cbn [base displacement index]. now rewrite Z.add_0_r. }
    rewrite At, Read. reflexivity.
Qed.

Theorem save_jobs b d bits :
  StatAt (dmem d) b -> (exists x, load 8 (dmem d) (jobsWord d) = Some x) ->
  drive argvExecute 2 (State d (site b 1498386)) bits =
    Some (State (prepared d) (site b 1498393),bits).
Proof.
  intros Code Space.
  pose proof (fd_copy b 1498386 1498388 d bits saveFd RBP
    ltac:(cbn [saveFd List.length]; lia) eq_refl ltac:(intro; reflexivity)
    (subbytes _ b 1498378 statText 8 saveFd eq_refl Code)) as Save.
  pose proof (spill_step b (setReg d RBP (fd d)) bits Space
    (subbytes _ b 1498378 statText 10 spillJobs eq_refl Code)) as Spill.
  apply lift_scalar. refine (link _ _ _ _ _ _ _ 1 _ _ Save _).
  exact (link _ _ _ _ _ _ _ 0 _ _ Spill eq_refl).
Qed.

Lemma buffer_step b d bits :
  BytesAt (dmem d) (site b 1498393) bufferPtr ->
  Step b 1498393 d bits 1498398 (setReg d RSI (buffer d)) bits.
Proof.
  intro Code. refine (regular_step b 1498393 1498398 d bits bufferPtr
    (Lea RSI (Addr RSP None 40)) 5 _ _ _ eq_refl _ _ Code).
  - cbn [bufferPtr List.length]. lia.
  - intro. reflexivity.
  - intro. cbn [interp]. unfold addr. cbn [base displacement index].
    rewrite Z.add_0_r. reflexivity.
Qed.

(** Recheck the instruction bytes in the memory after the stack write. *)
Theorem stat_call b d bits :
  StatAt (dmem d) b -> Ready d ->
  drive argvExecute 3 (State d (site b 1498393)) bits =
    Some (State (statCall b d) (site b 2633328),bits).
Proof.
  intros Code Free.
  pose proof (buffer_step b d bits
    (subbytes _ b 1498378 statText 15 bufferPtr eq_refl Code)) as Ptr.
  pose proof (fd_copy b 1498398 1498400 (setReg d RSI (buffer d)) bits passFd RDI
    ltac:(cbn [passFd List.length]; lia) eq_refl ltac:(intro; reflexivity)
    (subbytes _ b 1498378 statText 20 passFd eq_refl Code)) as Pass.
  pose proof (direct_call b 1498400 1498405 2633328 1134923 (statArgs d)
    bits statDisp eq_refl eq_refl eq_refl eq_refl Free
    (subbytes _ b 1498378 statText 22 (B 232 :: statDisp) eq_refl Code)) as Call.
  apply lift_scalar. refine (link _ _ _ _ _ _ _ 2 _ _ Ptr _).
  refine (link _ _ _ _ _ _ _ 1 _ _ Pass _).
  exact (link _ _ _ _ _ _ _ 0 _ _ Call eq_refl).
Qed.

Lemma stat_ne b d bits :
  BytesAt (dmem d) (site b 1498407) statError ->
  Step b 1498407 d bits (if test CNE (status d) then 1498498 else 1498409) d bits.
Proof.
  intro Code. refine (conditional b 1498407 1498409 1498498 89 d bits statError CNE
    _ eq_refl eq_refl _ _ Code).
  - cbn [statError List.length]. lia.
  - intro. reflexivity.
  - intro suffix. set (p := site b 1498407).
    change ((if X64Words.eqb (add (offset p 2) (W 89)) (add (offset p 2) (W 89))
      then Some (JumpIf CNE EmptyString,2%nat) else None) =
      Some (JumpIf CNE EmptyString,2%nat)).
    now rewrite X64Words.eqb_refl.
Qed.

Theorem stat_branch b d bits :
  StatAt (dmem d) b ->
  drive argvExecute 2 (State d (site b 1498405)) bits =
    Some (State (testedResult d bits)
      (site b (if negb (low d RAX =? 0) then 1498498 else 1498409)),skip bits).
Proof.
  intro Code.
  pose proof (test32_step b 1498405 1498407 d bits (B 192) RAX eq_refl
    ltac:(intro; reflexivity) (subbytes _ b 1498378 statText 27 testStat eq_refl Code)) as Check.
  pose proof (stat_ne b (testedResult d bits) (skip bits)
    (subbytes _ b 1498378 statText 29 statError eq_refl Code)) as Branch.
  unfold testedResult in Branch. rewrite tested_ne in Branch.
  apply lift_test. exact (X64MainMoves.drive_more testExecute 1 1 _ _ _ _ _ _ Check
    (single _ _ _ _ _ _ _ Branch)).
Qed.

End X64MainFstat.
Print Assumptions X64MainFstat.open_branch X64MainFstat.save_jobs
  X64MainFstat.stat_call X64MainFstat.stat_branch.
