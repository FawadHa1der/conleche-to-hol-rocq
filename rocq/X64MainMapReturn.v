(** The first mmap may change memory. The service ends before RET,
    preserving the stack word, the live registers, the image and jobs.
    On MAP_FAILED the caller reaches the same fallback as the stat checks. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Proofs X64CallHoare
  X64SetupStoreBytes X64ExecutionBound X64MainMoves X64ELFMapping X64OutputExecution
  X64OutputSteps X64OutputFrame X64OutputCalls X64OutputPaths X64OutputDispatch X64OutputReturn
  X64MainArgvReturn X64MainTest32 X64MainDec32 X64MainOpenReturn X64MainMapDecode
  X64MainMapCall X64MainMapRoute AguaLPhysicalLayout.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Proofs X64CallHoare
  X64SetupStoreBytes X64ExecutionBound X64MainMoves X64ELFMapping X64OutputExecution
  X64OutputSteps X64OutputFrame X64OutputCalls X64OutputPaths X64OutputDispatch X64OutputReturn
  X64MainArgvReturn X64MainTest32 X64MainDec32 X64MainOpenReturn X64MainMapDecode
  X64MainMapCall X64MainMapRoute AguaLPhysicalLayout.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainMapReturn.

Definition cmpFailed := [B 72; B 131; B 248; B 255].
Definition jumpFailed := [B 116; B 22].
Definition saveMapping := [B 73; B 137; B 199].
Definition copyDescriptor := [B 137; B 239].
Definition closeDisp := [B 26; B 81; B 17; B 0].
Definition closeText := cmpFailed ++ jumpFailed ++ saveMapping ++ copyDescriptor ++
  (B 232 :: closeDisp).
Definition CloseAt m b := BytesAt m (site b 1498470) closeText.

Lemma close_loaded f b m :
  ImageAt f b m -> FileAt f 1494374 closeText -> CloseAt m b.
Proof.
  intros Image Code. refine (to_bytes f b m 1498470 1494374 closeText Image Code _).
  intros i Bound. change (i < 16)%nat in Bound. unfold Offsets. lia.
Qed.

Definition checked d := compared d RAX (-1).
Definition copied d := setReg d RDI (W (low d RBP)).
Definition withMapping d := setReg d R15 (regs d RAX).
Definition closeArgs d := copied (withMapping d).
Definition closeCall b d := callState (closeArgs d) (site b 1498486).

Local Opaque W U load store mapExecute.

Lemma compare_step b d bits :
  BytesAt (dmem d) (site b 1498470) cmpFailed ->
  Step b 1498470 d bits 1498474 (checked d) bits.
Proof.
  intro Code. refine (regular_step b 1498470 1498474 d bits cmpFailed
    (Cmp (Reg RAX) (Imm (-1))) 4 _ _ _ eq_refl _ _ Code).
  - cbn [cmpFailed List.length]. lia.
  - intro. reflexivity.
  - intro. cbn [interp]. rewrite readReg64. reflexivity.
Qed.

Lemma jump_step b d bits :
  BytesAt (dmem d) (site b 1498474) jumpFailed ->
  Step b 1498474 d bits (if test CE (status d) then 1498498 else 1498476) d bits.
Proof.
  intro Code. refine (conditional b 1498474 1498476 1498498 22 d bits jumpFailed CE
    _ eq_refl eq_refl _ _ Code).
  - cbn [jumpFailed List.length]. lia.
  - intro. reflexivity.
  - intro suffix. set (p := site b 1498474).
    change ((if X64Words.eqb (add (offset p 2) (W 22)) (add (offset p 2) (W 22))
      then Some (JumpIf CE EmptyString,2%nat) else None) =
      Some (JumpIf CE EmptyString,2%nat)).
    now rewrite X64Words.eqb_refl.
Qed.

Theorem result_branch b d bits :
  CloseAt (dmem d) b ->
  drive mapExecute 2 (State d (site b 1498470)) bits =
    Some (State (checked d)
      (site b (if X64Words.eqb (regs d RAX) (W (-1)) then 1498498 else 1498476)),bits).
Proof.
  intro Code.
  pose proof (compare_step b d bits
    (subbytes _ b 1498470 closeText 0 cmpFailed eq_refl Code)) as Compare.
  pose proof (jump_step b (checked d) bits
    (subbytes _ b 1498470 closeText 4 jumpFailed eq_refl Code)) as Jump.
  assert (Same : test CE (status (checked d)) = X64Words.eqb (regs d RAX) (W (-1)))
    by exact (cmp_equal (regs d RAX) (W (-1))).
  rewrite Same in Jump.
  apply lift_argv, lift_scalar. refine (link _ _ _ _ _ _ _ 1 _ _ Compare _).
  exact (link _ _ _ _ _ _ _ 0 _ _ Jump eq_refl).
Qed.

Lemma copy_step b d bits :
  BytesAt (dmem d) (site b 1498479) copyDescriptor ->
  Step b 1498479 d bits 1498481 (copied d) bits.
Proof.
  intro Code. refine (regular_step b 1498479 1498481 d bits copyDescriptor
    (Mov32 (Reg RDI) (Reg RBP)) 2 _ _ _ eq_refl _ _ Code).
  - cbn [copyDescriptor List.length]. lia.
  - intro. reflexivity.
  - intro. cbn [interp readRM]. rewrite writeReg32_zero_extends.
    change (2 ^ (8 * Z.of_nat 4)) with 4294967296.
    pose proof (low_word _ (low_range d RBP)) as Same.
    unfold low, lo32 in Same. rewrite Same. reflexivity.
Qed.

Theorem close_call b d bits :
  CloseAt (dmem d) b -> Ready d ->
  drive mapExecute 3 (State d (site b 1498476)) bits =
    Some (State (closeCall b d) (site b 2633360),bits).
Proof.
  intros Code Space.
  pose proof (move64 b 1498476 1498479 d bits saveMapping R15 RAX eq_refl
    ltac:(intro; reflexivity) (subbytes _ b 1498470 closeText 6 saveMapping eq_refl Code)
    ltac:(cbn [saveMapping List.length]; lia)) as Save.
  pose proof (copy_step b (withMapping d) bits
    (subbytes _ b 1498470 closeText 9 copyDescriptor eq_refl Code)) as Pass.
  pose proof (direct_call b 1498481 1498486 2633360 1134874 (closeArgs d) bits closeDisp
    eq_refl eq_refl eq_refl eq_refl Space
    (subbytes _ b 1498470 closeText 11 (B 232 :: closeDisp) eq_refl Code)) as Call.
  apply lift_argv, lift_scalar.
  refine (link _ _ _ _ _ _ _ 2 _ _ Save _).
  refine (link _ _ _ _ _ _ _ 1 _ _ Pass _).
  exact (link _ _ _ _ _ _ _ 0 _ _ Call eq_refl).
Qed.

Definition MapFrame b sp sent stop p :=
  FstatFrame b sp sent stop p /\ regs stop R14 = regs sent R14.

Definition CloseRequest f b sp jobs desc size ptr out :=
  regs out RDI = W (lo32 (U desc)) /\ regs out R14 = size /\ regs out R15 = ptr /\
  regs out RSP = address sp /\
  load 8 (dmem out) (regs out RSP) = Some (U (site b 1498486)) /\
  load 8 (dmem out) (address (sp+40)) = Some (U jobs) /\ ImageAt f b (dmem out).

Theorem map_return f b sp jobs path desc size sent stop p bits :
  0 <= b -> 2642696+b <= Z.of_nat sp -> Z.of_nat (sp+48) < wordModulus ->
  FileAt f 1494374 closeText ->
  MapRequest f b sp jobs path desc size sent -> MapFrame b sp sent stop p ->
  (regs stop RAX = W (-1) ->
    exists out, drive mapExecute 3 (State stop p) bits =
      Some (State out (site b 1498498),bits) /\
      Fallback f b sp jobs path desc (dmem stop) out) /\
  (regs stop RAX <> W (-1) ->
    exists out, drive mapExecute 6 (State stop p) bits =
      Some (State out (site b 2633360),bits) /\
      CloseRequest f b sp jobs desc size (regs stop RAX) out /\
      dmem out = store 8 (dmem stop) (address sp) (U (site b 1498486))).
Proof.
  intros Low Above Fit File (_ & _ & _ & _ & _ & _ & BP & Path & Size & Slot & Return & Jobs & Image)
    [Preserved KeepSize].
  destruct Preserved as (Frame & KeepBP & KeepPath & KeepJobs).
  destruct (popped f b sent stop p (site b 1498470) bits Image Return Frame)
    as (Ret & Loaded & Push & Word).
  pose proof (close_loaded _ _ _ Loaded File) as Code.
  pose proof (result_branch b (retData stop) bits Code) as Branch.
  pose proof (X64MainMoves.drive_more mapExecute 1 2 _ _ _ _ _ _
    (lift_argv _ _ _ _ (lift_test _ _ _ _ Ret)) Branch) as Run.
  change (regs (retData stop) RAX) with (regs stop RAX) in Run.
  set (d := checked (retData stop)).
  assert (SP : callSP d = address sp) by exact (eq_trans Push Slot).
  assert (Free : Ready d).
  { change (exists x, load 8 (dmem stop) (callSP (retData stop)) = Some x).
    rewrite Push. exists (U (site b 1498470)). exact Word. }
  assert (Saved : load 8 (dmem stop) (address (sp+40)) = Some (U jobs))
    by exact (eq_trans KeepJobs Jobs).
  split.
  - intro Failed. rewrite (proj2 (X64Words.eqb_spec _ _) Failed) in Run.
    exists d. split; [exact Run|].
    split; [exact (eq_trans KeepBP BP)|]. split; [exact (eq_trans KeepPath Path)|].
    split; [exact (caller_stack d sp SP)|]. split; [exact Saved|].
    split; [reflexivity|]. exact (conj Loaded Free).
  - intro Good. rewrite (proj2 (X64Words.eqb_false _ _) Good) in Run.
    assert (Stored : dmem (closeCall b d) =
      store 8 (dmem stop) (address sp) (U (site b 1498486))) by (rewrite <- SP; reflexivity).
    exists (closeCall b d). split.
    + exact (X64MainMoves.drive_more mapExecute 3 3 _ _ _ _ _ _ Run (close_call b d bits Code Free)).
    + split; [|exact Stored].
      split; [exact (f_equal (fun w => W (lo32 (U w))) (eq_trans KeepBP BP))|].
      split; [exact (eq_trans KeepSize Size)|]. split; [reflexivity|].
      split; [exact SP|].
      split; [exact (@call_return_word (closeArgs d) (site b 1498486))|].
      split.
      * rewrite Stored, store_preserves_disjoint_word by exact (apart sp Fit). exact Saved.
      * rewrite Stored. apply keep_store; [exact Low|exact Above|lia|exact Loaded].
Qed.

End X64MainMapReturn.
Print Assumptions X64MainMapReturn.map_return.
