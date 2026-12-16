(** The region mapper returns a pointer in RAX. Main saves the result
    even on failure. The successful path starts exactly at the first
    instruction of X64MainLoopRun.all_slots. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Proofs X64CallHoare
  X64SetupStoreBytes X64ExecutionBound X64MainMoves X64PrintGuard X64ELFMapping
  X64OutputExecution X64OutputSteps X64OutputFrame X64OutputCalls X64OutputDispatch
  X64OutputReturn X64CallerSelect X64MainAdvance X64MainLoop X64MainLoopEntry
  X64MainLoopChain X64MainLoopRun X64MainArgvReturn X64MainTest32 X64MainDec32
  X64MainOpenReturn X64MainMapDecode X64MainMapReturn X64MainCloseDecode X64MainClose
  X64MainRegionCall AguaLPhysicalLayout.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Proofs X64CallHoare
  X64SetupStoreBytes X64ExecutionBound X64MainMoves X64PrintGuard X64ELFMapping
  X64OutputExecution X64OutputSteps X64OutputFrame X64OutputCalls X64OutputDispatch
  X64OutputReturn X64CallerSelect X64MainAdvance X64MainLoop X64MainLoopEntry
  X64MainLoopChain X64MainLoopRun X64MainArgvReturn X64MainTest32 X64MainDec32
  X64MainOpenReturn X64MainMapDecode X64MainMapReturn X64MainCloseDecode X64MainClose
  X64MainRegionCall AguaLPhysicalLayout.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainRegionReturn.

Definition saveBase := [B 72; B 137; B 4; B 36].
Definition failureDisp := [B 174; B 3; B 0; B 0].
Definition resultText := saveBase ++ cmpFailed ++ (B 15 :: B 132 :: failureDisp).
Definition ResultAt m b := BytesAt m (site b 1498738) resultText.
Definition putBase d := setMem d (store 8 (dmem d) (regs d RSP) (U (regs d RAX))).
Definition nextSite w := if X64Words.eqb w (W (-1)) then 1499694 else 1498752.

Lemma loaded_result f b m :
  ImageAt f b m -> FileAt f 1494642 resultText -> ResultAt m b.
Proof.
  intros Image Code. refine (to_bytes f b m 1498738 1494642 resultText Image Code _).
  intros i Bound. change (i < 14)%nat in Bound. unfold Offsets. lia.
Qed.

Local Opaque W U load store closeExecute mapExecute loopExecute.

Lemma put_step b d bits :
  (exists x, load 8 (dmem d) (regs d RSP) = Some x) ->
  BytesAt (dmem d) (site b 1498738) saveBase ->
  Step b 1498738 d bits 1498742 (putBase d) bits.
Proof.
  intros [x Room] Code.
  refine (regular_step b 1498738 1498742 d bits saveBase
    (Mov64 (Mem (Addr RSP None 0)) (RM (Reg RAX))) 4 _ _ _ eq_refl _ _ Code).
  - cbn [saveBase List.length]. lia.
  - intro. reflexivity.
  - intro. cbn [interp readOp]. rewrite readReg64. cbn [writeRM]. unfold writeMem.
    assert (At : addr d (Addr RSP None 0) = regs d RSP).
    { unfold addr. cbn [base displacement index]. rewrite !Z.add_0_r, W_U. reflexivity. }
    rewrite At, Room. reflexivity.
Qed.

Lemma compare_step b d bits :
  BytesAt (dmem d) (site b 1498742) cmpFailed ->
  Step b 1498742 d bits 1498746 (checked d) bits.
Proof.
  intro Code. refine (regular_step b 1498742 1498746 d bits cmpFailed
    (Cmp (Reg RAX) (Imm (-1))) 4 _ _ _ eq_refl _ _ Code).
  - cbn [cmpFailed List.length]. lia.
  - intro. reflexivity.
  - intro. cbn [interp]. rewrite readReg64. reflexivity.
Qed.

Lemma result_run b d bits :
  ResultAt (dmem d) b -> ResultAt (dmem (putBase d)) b ->
  (exists x, load 8 (dmem d) (regs d RSP) = Some x) ->
  drive closeExecute 3 (State d (site b 1498738)) bits =
    Some (State (checked (putBase d)) (site b (nextSite (regs d RAX))),bits).
Proof.
  intros Before After Room.
  pose proof (put_step b d bits Room
    (subbytes _ b 1498738 resultText 0 saveBase eq_refl Before)) as Store.
  pose proof (compare_step b (putBase d) bits
    (subbytes _ b 1498738 resultText 4 cmpFailed eq_refl After)) as Cmp.
  pose proof (near_step b 1498746 1498752 1499694 942 (checked (putBase d)) bits
    (B 132) failureDisp CE eq_refl eq_refl eq_refl eq_refl eq_refl
    (subbytes _ b 1498738 resultText 8 (B 15 :: B 132 :: failureDisp) eq_refl After)) as Jump.
  assert (Same : test CE (status (checked (putBase d))) =
    X64Words.eqb (regs d RAX) (W (-1))) by exact (cmp_equal (regs d RAX) (W (-1))).
  rewrite Same in Jump.
  apply lift_map, lift_argv, lift_scalar.
  refine (link _ _ _ _ _ _ _ 2 _ _ Store _).
  refine (link _ _ _ _ _ _ _ 1 _ _ Cmp _).
  exact (link _ _ _ _ _ _ _ 0 _ _ Jump eq_refl).
Qed.

Definition RegionFrame b sp sent stop p :=
  CloseFrame b sp sent stop p /\
  load 8 (dmem stop) (address (sp+16)) = load 8 (dmem sent) (address (sp+16)) /\
  exists x, load 8 (dmem stop) (address (sp+8)) = Some x.

Definition LoopInput f b sp jobs size ptr v d :=
  InputReady f b sp jobs size ptr d /\ Live f b sp d /\ Slot d 0 v /\
  load 8 (dmem d) (address (sp+16)) = Some (U (W regionSize)).

Theorem region_return f b sp jobs size ptr sent stop p bits :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  FileAt f 1494642 resultText -> RegionRequest f b sp jobs size ptr sent ->
  RegionFrame b sp sent stop p ->
  exists out, drive closeExecute 4 (State stop p) bits =
    Some (State out (site b (nextSite (regs stop RAX))),bits) /\
    LoopInput f b sp jobs size ptr (regs stop RAX) out /\
    dmem out = store 8 (dmem stop) (address (sp+8)) (U (regs stop RAX)).
Proof.
  intros Low Above Top File (_ & _ & _ & _ & _ & _ & Len & Ptr & SP & Return & Size & Jobs & Image)
    (Preserved & KeepSize & Room).
  destruct Preserved as (Frame & KeepLen & KeepPtr & KeepJobs).
  destruct (popped f b sent stop p (site b 1498738) bits Image Return Frame)
    as (Ret & Loaded & Push & Word).
  set (d := retData stop).
  set (out := checked (putBase d)).
  assert (Pos : callSP d = address sp) by exact (eq_trans Push SP).
  pose proof (caller_stack d sp Pos) as Stack.
  assert (Write : dmem out = store 8 (dmem stop) (address (sp+8)) (U (regs stop RAX)))
    by (rewrite <- Stack; reflexivity).
  assert (After : ImageAt f b (dmem out)).
  { rewrite Write. apply keep_store; [exact Low|lia|lia|exact Loaded]. }
  assert (Free : Ready out).
  { exists (U (site b 1498738)).
    change (load 8 (dmem out) (callSP d) = Some (U (site b 1498738))).
    rewrite Pos, Write, store_preserves_disjoint_word by (apply apart_locals; lia).
    rewrite SP in Word. exact Word. }
  rewrite <- Stack in Room.
  pose proof (result_run b d bits (loaded_result _ _ _ Loaded File)
    (loaded_result _ _ _ After File) Room) as Steps.
  exists out. split.
  - exact (X64MainMoves.drive_more closeExecute 1 3 _ _ _ _ _ _
      (lift_map _ _ _ _ (lift_argv _ _ _ _ (lift_test _ _ _ _ Ret))) Steps).
  - split; [|exact Write]. split.
    + split; [exact (eq_trans KeepLen Len)|]. split; [exact (eq_trans KeepPtr Ptr)|].
      split; [exact Stack|]. split.
      * rewrite Write, store_preserves_disjoint_word by (apply apart_locals; lia).
        exact (eq_trans KeepJobs Jobs).
      * exact (conj After Free).
    + split; [exact (conj After (conj Pos Free))|]. split.
      * unfold Slot. rewrite offset_zero.
        change (load 8 (dmem out) (regs d RSP) = Some (U (regs stop RAX))).
        rewrite Write, Stack. apply load_store_word.
      * rewrite Write, store_preserves_disjoint_word by (apply apart_locals; lia).
        exact (eq_trans KeepSize Size).
Qed.

Theorem region_slots act f b sp jobs size ptr sent stop p bits base :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  FileAt f 1494642 resultText -> RegionRequest f b sp jobs size ptr sent ->
  RegionFrame b sp sent stop p -> regs stop RAX = W base -> fits base ->
  EntryFile f -> BodyFile f -> Returns act f b base ->
  exists d out final rest,
    drive closeExecute 4 (State stop p) bits = Some (State d (site b 1498752),bits) /\
    LoopInput f b sp jobs size ptr (W base) d /\
    drive closeExecute 23 (State d (site b 1498752)) bits =
      Some (State out (site b 2633440),skip (skip (skip bits))) /\
    Visits act b base 180 0 d out (skip (skip (skip bits))) final rest /\
    regs final RBP = W 0 /\ Live f b sp final /\ Kept d final.
Proof.
  intros Low Above Top File Req Frame Base Fits Entry Body Service.
  destruct (region_return f b sp jobs size ptr sent stop p bits Low Above Top File Req Frame)
    as (d & Steps & Input & Write).
  rewrite Base in Steps, Input.
  assert (Ok : W base <> W (-1)).
  { intro Bad. apply (f_equal U) in Bad.
    destruct Fits as [Bot Bound]. unfold regionSize in Bound.
    rewrite (U_W base), Z.mod_small in Bad by lia.
    rewrite (U_W (-1)) in Bad. change (base = 18446744073709551615) in Bad.
    unfold wordModulus in Bound. lia. }
  unfold nextSite in Steps. rewrite (proj2 (X64Words.eqb_false _ _) Ok) in Steps.
  destruct Input as (Args & Running & Pos & Saved).
  destruct (all_slots act f b sp base d bits Low Above ltac:(lia) Fits Entry Body Service Running Pos)
    as (out & final & rest & Run & Tail).
  exists d,out,final,rest. split; [exact Steps|]. split.
  - exact (conj Args (conj Running (conj Pos Saved))).
  - split; [|exact Tail]. apply lift_map, lift_argv, lift_test, lift_loop. exact Run.
Qed.

End X64MainRegionReturn.
Print Assumptions X64MainRegionReturn.region_return X64MainRegionReturn.region_slots.
