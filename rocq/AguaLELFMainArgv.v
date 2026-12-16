(** From the actual main entry through argument selection. The three
    file slices all refer to the same byte function. Recover the
    argument read from before the PUSHes and the ELF mapping. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes X64ExecutionBound X64CallHoare X64MainMoves
  X64OutputSteps X64OutputFrame X64OutputExecution X64CallerExecution X64PLTExecution
  X64MainTail X64MainReturnFrame X64MainPrologue X64MainArgv
  X64ELFMapping X64ELFCall X64ELFMainCall X64ELFContent X64ELFRelocations
  X64ELFSparse X64ELFRequestPieces AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLCheckerImage AguaLELFCallerStack AguaLELFChecker AguaLELFWholeImage AguaLELFRequestImage
  AguaLELFMainPrologue.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames
  X64SetupStoreBytes X64ExecutionBound X64CallHoare X64MainMoves
  X64OutputSteps X64OutputFrame X64OutputExecution X64CallerExecution X64PLTExecution
  X64MainTail X64MainReturnFrame X64MainPrologue X64MainArgv
  X64ELFMapping X64ELFCall X64ELFMainCall X64ELFContent X64ELFRelocations
  X64ELFSparse X64ELFRequestPieces AguaLPhysicalLayout AguaLPhysicalMemory
  AguaLCheckerImage AguaLELFCallerStack AguaLELFChecker AguaLELFWholeImage AguaLELFRequestImage
  AguaLELFMainPrologue.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLELFMainArgv.

Definition clearOf lo hi (x : X64ELFSparse.piece) :=
  (limit x <=? lo) || (hi <=? fst x).

Lemma skipped lo hi xs other pos :
  forallb (clearOf lo hi) xs = true -> lo <= pos < hi ->
  overlay xs other pos = other pos.
Proof.
  induction xs as [|[a bs] xs IH]; intros OK Range; [reflexivity|].
  cbn [forallb] in OK. apply andb_true_iff in OK as [Here Tail].
  unfold clearOf,limit in Here. cbn [fst snd] in Here.
  rewrite orb_true_iff, !Z.leb_le in Here.
  cbn [overlay]. destruct Here.
  - rewrite put_after by lia. exact (IH Tail Range).
  - rewrite put_before by lia. exact (IH Tail Range).
Qed.

Lemma gaps :
  forallb (clearOf 1494177 1494215) (ByOffset.sort pieces) = true /\
  forallb (clearOf 3764 3772) (ByOffset.sort pieces) = true.
Proof. vm_compute. split; reflexivity. Qed.

Local Opaque pieces checkerText.
Lemma linked_slice f lo hi xs :
  2824 <= lo -> hi <= 1496380 -> lo + Z.of_nat (List.length xs) = hi ->
  forallb (clearOf lo hi) (ByOffset.sort pieces) = true ->
  FileAt f lo xs -> FileAt (linked (octet f)) lo xs.
Proof.
  intros Low High Size Clear [_ [_ Read]]. split; [lia|]. split.
  - change (lo + Z.of_nat (List.length xs) <= 2711704). lia.
  - intros i x At.
    assert (I : (i < List.length xs)%nat).
    { apply nth_error_Some. rewrite At. discriminate. }
    unfold linked,rebuild. rewrite (checker_outside _ _ _ checker_extent) by lia.
    rewrite (skipped _ _ _ _ _ Clear) by lia. exact (Read i x At).
Qed.

Lemma linked_argv f :
  FileAt f 1494177 argvText ->
  FileAt (linked (octet f)) 1494177 argvText.
Proof.
  exact (linked_slice f 1494177 1494215 argvText ltac:(lia) ltac:(lia)
    ltac:(rewrite argv_size; reflexivity) (proj1 gaps)).
Qed.

Lemma linked_jobs f :
  FileAt f 3764 jobsText ->
  FileAt (linked (octet f)) 3764 jobsText.
Proof.
  exact (linked_slice f 3764 3772 jobsText ltac:(lia) ltac:(lia)
    ltac:(rewrite jobs_size; reflexivity) (proj2 gaps)).
Qed.

Local Opaque stackPointer W U linked pltExecute.
Lemma stack_bounds :
  2642696 + 4194304 <= Z.of_nat stackPointer /\
  Z.of_nat (stackPointer+392) < wordModulus.
Proof.
  rewrite Nat2Z.inj_add,stack_address. unfold wordModulus. split; lia.
Qed.

Lemma file_ok f : CheckerFile (linked (octet f)) checkerText.
Proof.
  destruct (linked_image (octet f)) as [[Guard _] _]. exact (checker_slices_at _ _ Guard).
Qed.

Lemma image f value d after :
  Retained stackPointer (install (linked (octet f)) 4194304 value (dmem d)) (dmem after) ->
  ImageAt (linked (octet f)) 4194304 (dmem after).
Proof.
  intros Keep a p Range.
  destruct stack_bounds as [High Fit].
  unfold Offsets in Range.
  assert (Site : U (site 4194304 a) = a + 4194304) by (apply site_value; lia).
  assert (Away : Outside stackPointer (site 4194304 a)).
  { intros j J Eq. rewrite Eq,address_value in Site by lia. lia. }
  rewrite Keep by exact Away. rewrite (installed _ _ _ _ _ _ (file_ok f)), Site.
  replace (a+4194304-4194304) with a by lia. rewrite relocate_outside.
  - destruct Range as [[Ro ->]|[Ex ->]].
    + apply read_only_mapping. lia.
    + apply executable_mapping. lia.
  - intros slot Member. pose proof (checker_relocations slot Member). lia.
Qed.

(** The eight bytes lie outside both the image and the save area.
    Use the actual wrapping offset in the condition and in the read. *)
Definition ExternalWord p :=
  forall i, (i < 8)%nat ->
    (U (offset p i) < 4194304 \/ 2642696 + 4194304 <= U (offset p i)) /\
    Outside stackPointer (offset p i).

Lemma preserve_word f value d after p :
  Retained stackPointer (install (linked (octet f)) 4194304 value (dmem d)) (dmem after) ->
  ExternalWord p -> load 8 (dmem after) p = load 8 (dmem d) p.
Proof.
  intros Keep OutsideWord. apply load_ext. intros i I.
  destruct (OutsideWord i I) as [Gap Disjoint].
  rewrite Keep by exact Disjoint. exact (installed_outside _ _ _ _ _ _ (file_ok f) Gap).
Qed.

Lemma call_external : ExternalWord (address stackPointer).
Proof.
  intros i I. destruct stack_bounds as [Above Fit]. rewrite address_offset. split.
  - right. rewrite address_value by lia. lia.
  - intros j J Eq. apply (f_equal U) in Eq. rewrite !address_value in Eq by lia. lia.
Qed.

Definition Ready f d target :=
  FileAt f 1494160 prologue /\ FileAt f 1494177 argvText /\
  regs d RSP = address (stackPointer+384) /\
  Incoming stackPointer (dmem d) target /\ Saves (dmem d) stackPointer.

Definition Prepared f value d target after :=
  AtSetup d target after /\
  Retained stackPointer (install (linked (octet f)) 4194304 value (dmem d)) (dmem after) /\
  ImageAt (linked (octet f)) 4194304 (dmem after) /\
  argc after = argc d /\ regs after RSI = regs d RSI.

Lemma setup f value d target bits :
  Ready f d target ->
  exists after, drive pltExecute 7 (atMain f value d) bits =
      Some (State after (site 4194304 1498273),bits) /\
    Prepared f value d target after.
Proof.
  intros (Slice & _ & Head & Return & Room).
  destruct (enter_frame f value d target Slice Head Return Room bits)
    as (after & Steps & Facts & Keep).
  exists after. split; [exact Steps|]. split; [exact Facts|]. split; [exact Keep|].
  split; [exact (image f value d after Keep)|].
  pose proof (proj1 (proj2 Facts)) as Regs.
  split; [unfold argc; rewrite (Regs RDI ltac:(discriminate)); reflexivity|].
  exact (Regs RSI ltac:(discriminate)).
Qed.

Theorem count_branch f value d target bits :
  Ready f d target ->
  exists after, Prepared f value d target after /\
    drive pltExecute 10 (atMain f value d) bits = Some (State (X64MainArgv.checked after)
      (site 4194304 (if argc d <? 2 then 1499077 else 1498285)),bits).
Proof.
  intro Start. destruct (setup f value d target bits Start) as (after & Prefix & Facts).
  exists after. split; [exact Facts|].
  destruct Facts as (_ & _ & Image & Count & _).
  assert (Code : ArgvAt (dmem after) 4194304).
  { refine (to_bytes _ _ _ 1498273 1494177 argvText Image (linked_argv f (proj1 (proj2 Start))) _).
    intros i Bound. pose proof argv_size. unfold Offsets. lia. }
  pose proof (argc_branch 4194304 after bits Code) as Branch.
  rewrite Count in Branch.
  exact (drive_more _ 7 3 _ _ _ _ _ _ Prefix
    (lift_caller _ _ _ _ (lift_output _ _ _ _ Branch))).
Qed.

Definition SavedFrame d target out :=
  BytesAt (dmem out) (address (stackPointer+336)) (savedWords (regs d)) /\
  Incoming stackPointer (dmem out) target.

Lemma call_frame d target after arg :
  AtSetup d target after ->
  callSP after = address stackPointer ->
  SavedFrame d target (callState (compareArgs 4194304 (X64MainArgv.checked after) arg)
    (site 4194304 1498311)).
Proof.
  intros (_ & _ & Slots & Ret) SP. destruct stack_bounds as [_ Fit].
  set (m := store 8 (dmem after) (callSP after) (U (site 4194304 1498311))).
  change (BytesAt m (address (stackPointer+336)) (savedWords (regs d)) /\
    Incoming stackPointer m target).
  unfold m. rewrite SP. split.
  - intros i x At. rewrite store_word_frame; [exact (Slots _ _ At)|].
    assert (Bound : (i < List.length (savedWords (regs d)))%nat).
    { apply nth_error_Some. rewrite At. discriminate. }
    rewrite saved_size in Bound.
    intros j J Eq. rewrite !address_offset in Eq. apply (f_equal U) in Eq.
    rewrite !address_value in Eq by lia. lia.
  - exact (store_below stackPointer (dmem after) stackPointer (site 4194304 1498311) target Fit ltac:(lia) Ret).
Qed.

(** The first foreign call. The usage branch needs neither the argv
    read nor a load from the comparison CALL slot. *)
Theorem compare_request f value d target arg bits :
  Ready f d target -> FileAt f 3764 jobsText -> 2 <= argc d ->
  ExternalWord (offset (regs d RSI) 8) ->
  load 8 (dmem d) (offset (regs d RSI) 8) = Some (U arg) ->
  (exists v, load 8 (dmem d) (address stackPointer) = Some v) ->
  exists after out,
    drive pltExecute 7 (atMain f value d) bits =
      Some (State after (site 4194304 1498273),bits) /\
    Prepared f value d target after /\
    drive pltExecute 16 (atMain f value d) bits =
      Some (State out (site 4194304 2633280),bits) /\
    SavedFrame d target out /\
    out = callState (compareArgs 4194304 (X64MainArgv.checked after) arg) (site 4194304 1498311) /\
    regs out RDI = arg /\ regs out RSI = site 4194304 3764 /\ regs out RDX = W 7 /\
    regs out R14 = regs d RSI /\ regs out R15 = arg /\
    regs out RBP = W (lo32 (U (regs d RDI))) /\
    regs out RSP = address stackPointer /\
    load 8 (dmem out) (regs out RSP) = Some (U (site 4194304 1498311)) /\
    ImageAt (linked (octet f)) 4194304 (dmem out) /\ JobsAt (dmem out) 4194304.
Proof.
  intros Start Text Count Away Arg Slot.
  destruct (setup f value d target bits Start) as (after & Prefix & Facts).
  destruct Facts as (Frame & Keep & Image & N & Args).
  destruct stack_bounds as [Above Fit].
  assert (Read : load 8 (dmem after) (offset (regs after RSI) 8) = Some (U arg)).
  { rewrite Args, (preserve_word f value d after _ Keep Away). exact Arg. }
  assert (SP : callSP after = address stackPointer).
  { unfold callSP. rewrite (proj1 Frame). apply push_address. }
  rewrite <- (preserve_word f value d after _ Keep call_external) in Slot.
  destruct (file_request (linked (octet f)) 4194304 stackPointer after arg bits
    ltac:(lia) Above ltac:(lia) Image (linked_argv f (proj1 (proj2 Start))) (linked_jobs f Text)
    ltac:(rewrite N; exact Count) Read SP Slot) as (out & Call & StateEq & Results).
  exists after,out. split; [exact Prefix|]. split.
  - exact (conj Frame (conj Keep (conj Image (conj N Args)))).
  - split; [exact (drive_more _ 7 9 _ _ _ _ _ _ Prefix (lift_caller _ _ _ _ Call))|].
    split; [rewrite StateEq; exact (call_frame d target after arg Frame SP)|].
    split; [exact StateEq|].
    rewrite Args, (proj1 (proj2 Frame) RDI ltac:(discriminate)) in Results. exact Results.
Qed.

End AguaLELFMainArgv.
Print Assumptions AguaLELFMainArgv.count_branch AguaLELFMainArgv.compare_request.
