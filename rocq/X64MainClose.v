(** The two close return PCs converge on the same allocation code.
    The mapped path writes the BSS flag via C6 /0 and jumps. The buffered
    path lands directly at the allocation. The flag need only be backed
    at the instant of the store, and need not still be zero. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64CallHoare
  X64SetupStoreBytes X64NumericDecode X64NumericExecution X64ExecutionBound X64MainMoves
  X64CheckerELFBytes X64ELFSegments X64ELFRelocations X64ELFMapping X64OutputExecution
  X64OutputSteps X64OutputFrame X64OutputCalls X64OutputReturn X64MainArgvReturn
  X64MainDec32 X64MainOpenReturn X64MainMapDecode X64MainMapReturn X64MainCloseDecode
  AguaLPhysicalLayout AguaLPhysicalMemory.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64CallHoare
  X64SetupStoreBytes X64NumericDecode X64NumericExecution X64ExecutionBound X64MainMoves
  X64CheckerELFBytes X64ELFSegments X64ELFRelocations X64ELFMapping X64OutputExecution
  X64OutputSteps X64OutputFrame X64OutputCalls X64OutputReturn X64MainArgvReturn
  X64MainDec32 X64MainOpenReturn X64MainMapDecode X64MainMapReturn X64MainCloseDecode
  AguaLPhysicalLayout AguaLPhysicalMemory.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainClose.

Definition setMapped := [B 198; B 5; B 91; B 117; B 17; B 0; B 1].
Definition toRegion := [B 233; B 199; B 0; B 0; B 0].
Definition exitText := setMapped ++ toRegion.
Definition ExitAt m b := BytesAt m (site b 1498486) exitText.
Definition indicator b := site b 2642648.
Definition marked b m := putByte m (indicator b) (B 1).

Lemma exit_loaded f b m :
  ImageAt f b m -> FileAt f 1494390 exitText -> ExitAt m b.
Proof.
  intros Image Code. refine (to_bytes f b m 1498486 1494390 exitText Image Code _).
  intros i Bound. change (i < 12)%nat in Bound. unfold Offsets. lia.
Qed.

Theorem flag_initial f text b value old :
  CheckerFile f text -> 0 <= b -> 2642696+b < wordModulus ->
  install f b value old (indicator b) = Some (B 0).
Proof.
  intros File Low Top. unfold indicator.
  rewrite (installed _ _ _ _ _ _ File), site_value by lia.
  replace (2642648 + b - b) with 2642648 by lia.
  rewrite relocate_outside.
  - rewrite checker_loads. reflexivity.
  - intros off Inside. destruct (checker_writable_slot off Inside); lia.
Qed.

Lemma mark_image f b m :
  0 <= b -> 2642696+b < wordModulus ->
  ImageAt f b m -> ImageAt f b (marked b m).
Proof.
  intros Low Top Image a p Range. unfold marked, indicator.
  rewrite putByte_other; [exact (Image a p Range)|].
  intro Same. apply (f_equal U) in Same. unfold Offsets in Range.
  rewrite !site_value in Same by lia. lia.
Qed.

Lemma mark_stack b m sp i :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  (i <= 40)%nat ->
  load 8 (marked b m) (address (sp+i)) = load 8 m (address (sp+i)).
Proof.
  intros Low Above Top Within. apply load_ext. intros j J. unfold marked, indicator.
  apply putByte_other. rewrite address_offset. intro Same. apply (f_equal U) in Same.
  rewrite address_value, site_value in Same by lia. lia.
Qed.

Local Opaque closeExecute mapExecute.

Lemma mark_step b d bits x :
  dmem d (indicator b) = Some x ->
  BytesAt (dmem d) (site b 1498486) setMapped ->
  Hit b 1498486 d bits 1498493 (setMem d (marked b (dmem d))) bits.
Proof.
  intros Room Code.
  refine (close_step b 1498486 1498493 d bits setMapped (RipByte 1144155 (B 1)) 7
    _ _ _ eq_refl _ _ _ Code).
  - cbn [setMapped List.length]. lia.
  - intro. unfold Fresh. repeat split; reflexivity.
  - intro. reflexivity.
  - cbn [runClose]. rewrite (X64OutputSteps.relocate b 1498493 1144155 2642648 eq_refl).
    unfold writeMem. change (dmem d (site b 2642648) = Some x) in Room.
    cbn [load]. rewrite Room. reflexivity.
Qed.

Lemma jump_step b d bits :
  BytesAt (dmem d) (site b 1498493) toRegion ->
  Step b 1498493 d bits 1498697 d bits.
Proof.
  intro Code.
  destruct (current_prefix 15 _ _ _ Code ltac:(cbn [toRegion List.length]; lia))
    as [suffix Window].
  set (p := site b 1498493).
  assert (Target : numericTarget p (toRegion ++ suffix) = add (offset p 5) (W 199))
    by reflexivity.
  assert (Decode : numericDecode p (toRegion ++ suffix) = Some (Jump EmptyString,5%nat)).
  { change ((if X64Words.eqb (add (offset p 5) (W 199)) (add (offset p 5) (W 199))
      then Some (Jump EmptyString,5%nat) else None) = Some (Jump EmptyString,5%nat)).
    now rewrite X64Words.eqb_refl. }
  unfold Step. apply lift_step. unfold numericExecute. cbn [machine pc]. rewrite Window.
  fold p. rewrite Decode, Target. unfold p.
  rewrite (advance b 1498493 5 1498498 eq_refl),
    (X64OutputSteps.relocate b 1498498 199 1498697 eq_refl).
  reflexivity.
Qed.

Definition returnSite (mapped : bool) := if mapped then 1498486 else 1498697.
Definition resultMem (mapped : bool) b m := if mapped then marked b m else m.

Definition CloseAtCall (mapped : bool) f b sp jobs desc size ptr out :=
  regs out RDI = W (lo32 (U desc)) /\ regs out R14 = size /\ regs out R15 = ptr /\
  regs out RSP = address sp /\
  load 8 (dmem out) (regs out RSP) = Some (U (site b (returnSite mapped))) /\
  load 8 (dmem out) (address (sp+40)) = Some (U jobs) /\ ImageAt f b (dmem out).

Lemma mapped_request f b sp jobs desc size ptr out :
  CloseRequest f b sp jobs desc size ptr out ->
  CloseAtCall true f b sp jobs desc size ptr out.
Proof. exact (fun H => H). Qed.

Definition CloseFrame b sp sent stop p :=
  RetFrame b sent stop p /\
  regs stop R14 = regs sent R14 /\ regs stop R15 = regs sent R15 /\
  load 8 (dmem stop) (address (sp+40)) = load 8 (dmem sent) (address (sp+40)).

Definition InputReady f b sp jobs size ptr d :=
  regs d R14 = size /\ regs d R15 = ptr /\ regs d RSP = address (sp+8) /\
  load 8 (dmem d) (address (sp+40)) = Some (U jobs) /\
  ImageAt f b (dmem d) /\ Ready d.

Local Opaque W U load store.

Theorem close_return mapped f b sp jobs desc size ptr sent stop p bits :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  CloseAtCall mapped f b sp jobs desc size ptr sent -> CloseFrame b sp sent stop p ->
  (mapped = true -> FileAt f 1494390 exitText /\ exists x, dmem stop (indicator b) = Some x) ->
  exists out, drive closeExecute (if mapped then 3%nat else 1%nat) (State stop p) bits =
    Some (State out (site b 1498697),bits) /\
    InputReady f b sp jobs size ptr out /\
    dmem out = resultMem mapped b (dmem stop) /\
    (mapped = true -> dmem out (indicator b) = Some (B 1)).
Proof.
  intros Low Above Top (_ & Length & Pointer & Slot & Return & Saved & Image)
    (Frame & KeepLen & KeepPtr & KeepJobs) Mark.
  destruct (popped f b sent stop p (site b (returnSite mapped)) bits Image Return Frame)
    as (Ret & Loaded & Push & Word).
  pose proof (lift_map _ _ _ _ (lift_argv _ _ _ _ (lift_test _ _ _ _ Ret))) as Run.
  set (d := retData stop).
  assert (SP : callSP d = address sp) by exact (eq_trans Push Slot).
  assert (Stack : regs d RSP = address (sp+8)) by exact (caller_stack d sp SP).
  assert (Jobs : load 8 (dmem stop) (address (sp+40)) = Some (U jobs))
    by exact (eq_trans KeepJobs Saved).
  rewrite Slot in Word.
  destruct mapped.
  - destruct (Mark eq_refl) as [File [x Room]].
    pose proof (mark_image f b (dmem stop) Low ltac:(lia) Loaded) as After.
    set (out := setMem d (marked b (dmem stop))).
    pose proof (mark_step b d bits x Room
      (subbytes _ b 1498486 exitText 0 setMapped eq_refl (exit_loaded f b _ Loaded File))) as Write.
    pose proof (jump_step b out bits
      (subbytes _ b 1498486 exitText 7 toRegion eq_refl (exit_loaded f b _ After File))) as Jump.
    assert (Steps : drive closeExecute 2 (State d (site b 1498486)) bits =
      Some (State out (site b 1498697),bits)).
    { refine (follow _ _ _ _ _ _ _ 1 _ _ Write _).
      exact (follow _ _ _ _ _ _ _ 0 _ _ (known _ _ _ _ _ _ _ Jump) eq_refl). }
    exists out. split.
    + exact (X64MainMoves.drive_more closeExecute 1 2 _ _ _ _ _ _ Run Steps).
    + split.
      * split; [exact (eq_trans KeepLen Length)|]. split; [exact (eq_trans KeepPtr Pointer)|].
        split; [exact Stack|]. split.
        -- exact (eq_trans (mark_stack b (dmem stop) sp 40 Low Above Top ltac:(lia)) Jobs).
        -- split; [exact After|]. exists (U (site b (returnSite true))).
           change (load 8 (marked b (dmem stop)) (callSP d) = Some (U (site b (returnSite true)))).
           rewrite SP. pose proof (mark_stack b (dmem stop) sp 0 Low Above Top ltac:(lia)) as M.
           rewrite Nat.add_0_r in M. exact (eq_trans M Word).
      * split; [reflexivity|]. intro. apply putByte_same.
  - exists d. split; [exact Run|]. split.
    + split; [exact (eq_trans KeepLen Length)|]. split; [exact (eq_trans KeepPtr Pointer)|].
      split; [exact Stack|]. split; [exact Jobs|]. split; [exact Loaded|].
      exists (U (site b (returnSite false))). rewrite SP. exact Word.
    + split; [reflexivity|]. discriminate.
Qed.

End X64MainClose.
Print Assumptions X64MainClose.flag_initial X64MainClose.mapped_request X64MainClose.close_return.
