(** The complete 28-byte continuation of the sequential call in main.
    The obligations are the actual bytes at the return PC, the stack
    pointer after RET, and 48 readable bytes in main's save area. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership
  X64SetupStoreBytes X64NumericDecode X64NumericExecution X64ExecutionBound
  X64DecodeRM X64DecodeChecker X64ELFMainCall X64MainMoves
  AguaLGenLea AguaLPhysicalLayout AguaLPhysicalMemory.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64MemoryOwnership
  X64SetupStoreBytes X64NumericDecode X64NumericExecution X64ExecutionBound
  X64DecodeRM X64DecodeChecker X64ELFMainCall X64MainMoves
  AguaLGenLea AguaLPhysicalLayout AguaLPhysicalMemory.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainTail.

Definition adjust := [B 72; B 129; B 196; B 72; B 1; B 0; B 0].
Definition bx := [B 91].
Definition r12 := [B 65; B 92].
Definition r13 := [B 65; B 93].
Definition r14 := [B 65; B 94].
Definition r15 := [B 65; B 95].
Definition bp := [B 93].
Definition jumpDisp := [B 219; B 2; B 0; B 0].
Definition tailJump := B 233 :: jumpDisp.
Definition continuation := moves ++ adjust ++ bx ++ r12 ++ r13 ++ r14 ++ r15 ++ bp ++ tailJump.
Definition printPC bias := W (1499808 + bias).

Lemma adjust_decode p suffix :
  numericDecode p (adjust ++ suffix) = Some (Bin Add (Reg RSP) (Imm 328),7%nat).
Proof. reflexivity. Qed.

Definition adjusted d :=
  let a := W 328 in let b := regs d RSP in let v := add a b in
  setReg (setFlags d (addFlags a b v)) RSP v.

Lemma adjust_step d p bits :
  BytesAt (dmem d) p adjust ->
  choose (numericExecute (State d p)) bits =
    Some (State (adjusted d) (offset p (List.length adjust)),bits).
Proof.
  intro Code. destruct (current_prefix 15 _ _ _ Code ltac:(cbn [adjust List.length]; lia))
    as [suffix Window].
  unfold numericExecute. cbn [machine pc]. rewrite Window, adjust_decode.
  cbn [interp readOp]. rewrite readReg64, writeReg64. reflexivity.
Qed.

Lemma adjust_stack d sp :
  regs d RSP = address (sp+8) -> regs (adjusted d) RSP = address (sp+336).
Proof.
  intro Stack. change (add (W 328) (regs d RSP) = address (sp+336)).
  rewrite Stack. unfold address. rewrite W_add_W. apply (f_equal W). lia.
Qed.

Definition Saves m sp := forall k, (sp+336 <= k < sp+384)%nat -> Owned m (address k).

Lemma pop_step m sp k d p xs r bits :
  (List.length xs <= 15)%nat -> r <> RDI -> r <> RSI -> r <> RSP ->
  (forall suffix, numericDecode p (xs ++ suffix) =
    Some (Pop (Reg r),List.length xs)) ->
  BytesAt m p xs -> Saves m sp ->
  dmem d = m -> regs d RSP = address k -> (sp+336 <= k <= sp+376)%nat ->
  exists next,
    choose (numericExecute (State d p)) bits =
      Some (State next (offset p (List.length xs)),bits) /\
    dmem next = m /\ regs next RSP = address (k+8) /\
    regs next RDI = regs d RDI /\ regs next RSI = regs d RSI.
Proof.
  intros Length First Second Stack Decode Code Save Mem Ptr Range.
  assert (Readable : exists v, load 8 m (address k) = Some v).
  { apply load_owned. intros i I. rewrite address_offset. apply Save. lia. }
  destruct Readable as [v Read].
  destruct (current_prefix 15 _ _ _ Code Length) as [suffix Window].
  exists (setReg (setReg d RSP (add (address k) (W 8))) r (W v)).
  split.
  - unfold numericExecute. cbn [machine pc]. rewrite Mem, Window, Decode.
    cbn [interp]. unfold readMem. rewrite Ptr, Mem, Read, writeReg64. reflexivity.
  - split; [exact Mem|]. cbn [regs setReg].
    rewrite (@putReg_other _ r RSP _ ltac:(congruence)), putReg_same.
    rewrite (@putReg_other _ r RDI _ ltac:(congruence)), (@putReg_other _ r RSI _ ltac:(congruence)).
    unfold address. rewrite W_add_W. split; [apply (f_equal W); lia|split; reflexivity].
Qed.

Lemma disp_read suffix : signedLE 4 (jumpDisp ++ suffix) = Some 731.
Proof.
  apply (proj2 (signedLE_prefix 4 jumpDisp suffix 731 ltac:(vm_compute; reflexivity))).
Qed.

Lemma jump_target p suffix :
  numericTarget p (tailJump ++ suffix) = add (offset p 5) (W 731).
Proof.
  change (displacementTarget p 5 4 (jumpDisp ++ suffix) = add (offset p 5) (W 731)).
  unfold displacementTarget. now rewrite disp_read.
Qed.

Lemma jump_decode p suffix :
  numericDecode p (tailJump ++ suffix) = Some (Jump EmptyString,5%nat).
Proof.
  change (relative (fun _ => numericTarget p (tailJump ++ suffix))
    EmptyString p Jump 5 4 (jumpDisp ++ suffix) = Some (Jump EmptyString,5%nat)).
  unfold relative. rewrite disp_read, jump_target, X64Words.eqb_refl. reflexivity.
Qed.

Lemma jump_step m d p bits :
  BytesAt m p tailJump -> dmem d = m ->
  choose (numericExecute (State d p)) bits =
    Some (State d (add (offset p 5) (W 731)),bits).
Proof.
  intros Code Mem.
  destruct (current_prefix 15 _ _ _ Code ltac:(cbn [tailJump jumpDisp List.length]; lia))
    as [suffix Window].
  unfold numericExecute. cbn [machine pc].
  rewrite Mem, Window, jump_decode, jump_target. reflexivity.
Qed.

Theorem tail_run bias sp d bits :
  BytesAt (dmem d) (returnPC bias) continuation ->
  regs d RSP = address (sp+8) -> Saves (dmem d) sp ->
  exists next,
    drive numericExecute 10 (State d (returnPC bias)) bits =
      Some (State next (printPC bias),bits) /\
    dmem next = dmem d /\ regs next RSP = address (sp+384) /\
    regs next RDI = regs d RAX /\ regs next RSI = regs d RDX.
Proof.
  intros Code Stack Save. unfold continuation in Code.
  destruct (bytes_split _ _ _ _ Code) as [Move Rest1].
  destruct (bytes_split _ _ _ _ Rest1) as [Add Rest2].
  destruct (bytes_split _ _ _ _ Rest2) as [Bx Rest3].
  destruct (bytes_split _ _ _ _ Rest3) as [V12 Rest4].
  destruct (bytes_split _ _ _ _ Rest4) as [V13 Rest5].
  destruct (bytes_split _ _ _ _ Rest5) as [V14 Rest6].
  destruct (bytes_split _ _ _ _ Rest6) as [V15 Rest7].
  destruct (bytes_split _ _ _ _ Rest7) as [Bp Jump].
  pose proof (moved d _ bits Move) as Moves.
  change (drive numericExecute 2 (State d (returnPC bias)) bits =
    Some (State (args d) (offset (returnPC bias) (List.length moves)),bits)) in Moves.
  pose proof (adjust_step (args d) _ bits Add) as Adjust.
  pose proof (adjust_stack (args d) sp Stack) as Start.
  destruct (pop_step (dmem d) sp (sp+336)%nat (adjusted (args d)) _ bx RBX bits
    ltac:(cbn [bx List.length]; lia) ltac:(discriminate) ltac:(discriminate)
    ltac:(discriminate) ltac:(intro; reflexivity) Bx Save eq_refl Start ltac:(lia))
    as (d1 & Pop1 & M1 & S1 & A1 & B1).
  destruct (pop_step (dmem d) sp ((sp+336)+8)%nat d1 _ r12 R12 bits
    ltac:(cbn [r12 List.length]; lia) ltac:(discriminate) ltac:(discriminate)
    ltac:(discriminate) ltac:(intro; reflexivity) V12 Save M1 S1 ltac:(lia))
    as (d2 & Pop2 & M2 & S2 & A2 & B2).
  destruct (pop_step (dmem d) sp (((sp+336)+8)+8)%nat d2 _ r13 R13 bits
    ltac:(cbn [r13 List.length]; lia) ltac:(discriminate) ltac:(discriminate)
    ltac:(discriminate) ltac:(intro; reflexivity) V13 Save M2 S2 ltac:(lia))
    as (d3 & Pop3 & M3 & S3 & A3 & B3).
  destruct (pop_step (dmem d) sp ((((sp+336)+8)+8)+8)%nat d3 _ r14 R14 bits
    ltac:(cbn [r14 List.length]; lia) ltac:(discriminate) ltac:(discriminate)
    ltac:(discriminate) ltac:(intro; reflexivity) V14 Save M3 S3 ltac:(lia))
    as (d4 & Pop4 & M4 & S4 & A4 & B4).
  destruct (pop_step (dmem d) sp (((((sp+336)+8)+8)+8)+8)%nat d4 _ r15 R15 bits
    ltac:(cbn [r15 List.length]; lia) ltac:(discriminate) ltac:(discriminate)
    ltac:(discriminate) ltac:(intro; reflexivity) V15 Save M4 S4 ltac:(lia))
    as (d5 & Pop5 & M5 & S5 & A5 & B5).
  destruct (pop_step (dmem d) sp ((((((sp+336)+8)+8)+8)+8)+8)%nat d5 _ bp RBP bits
    ltac:(cbn [bp List.length]; lia) ltac:(discriminate) ltac:(discriminate)
    ltac:(discriminate) ltac:(intro; reflexivity) Bp Save M5 S5 ltac:(lia))
    as (d6 & Pop6 & M6 & S6 & A6 & B6).
  pose proof (jump_step _ d6 _ bits Jump M6) as Last.
  rewrite !offset_add in Last.
  change (choose (numericExecute (State d6 (offset (returnPC bias) 23))) bits =
    Some (State d6 (add (offset (returnPC bias) 28) (W 731)),bits)) in Last.
  assert (Destination : add (offset (returnPC bias) 28) (W 731) = printPC bias).
  { unfold offset, returnPC, printPC. rewrite U_W, W_add_mod, W_add_W.
    apply (f_equal W). change (1499049 + bias + 28 + 731 = 1499808 + bias). lia. }
  rewrite Destination in Last.
  exists d6. split.
  - refine (drive_more numericExecute 2 8 _ _ _ _ _ _ Moves _).
    cbn [drive]. rewrite Adjust, Pop1, Pop2, Pop3, Pop4, Pop5, Pop6.
    rewrite !offset_add.
    cbn [moves moveValue moveStatus adjust bx r12 r13 r14 r15 bp List.length List.app Nat.add].
    rewrite Last. reflexivity.
  - split; [exact M6|]. split.
    + rewrite S6. apply (f_equal address). lia.
    + rewrite A6,A5,A4,A3,A2,A1,B6,B5,B4,B3,B2,B1. split; reflexivity.
Qed.

End X64MainTail.
Print Assumptions X64MainTail.tail_run.
