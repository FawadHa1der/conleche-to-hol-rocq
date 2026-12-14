(** Construct the physical two-buffer ABI from the bytes, the allocation
    and the stack.  The witness needs only an ordered, non-wrapping
    placement. Other memory, flags and unrelated registers are arbitrary.
    No execution of mmap, the file reader or the C harness is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryOwnership
  AguaLPhysicalLayout AguaLPhysicalMemory AguaLAbiCall X64AbiOverlay X64ELFCall.
Import X64Words X64 X64Memory X64MemoryOwnership AguaLPhysicalLayout
  AguaLPhysicalMemory AguaLAbiCall X64AbiOverlay X64ELFCall.
Open Scope nat_scope.
Unset Implicit Arguments.
Module AguaLBufferCall.

Definition putBuffer (start : nat) (xs : list byte) (old : memory) (a : word) :=
  let x := Z.to_nat (U a) in
  if x <? start then old a else
    match nth_error xs (x-start) with
    | Some b => Some b
    | None => old a
    end.

Lemma buffer_byte start xs old i b :
  (Z.of_nat (start + i) < wordModulus)%Z ->
  nth_error xs i = Some b ->
  putBuffer start xs old (address (start+i)) = Some b.
Proof.
  intros Fit Read. unfold putBuffer. rewrite address_value by exact Fit.
  rewrite Nat2Z.id. cbv zeta. rewrite (proj2 (Nat.ltb_ge (start+i) start) ltac:(lia)).
  replace (start+i-start) with i by lia. now rewrite Read.
Qed.

Lemma buffer_outside start xs old x :
  (Z.of_nat x < wordModulus)%Z ->
  (x < start \/ start + List.length xs <= x) ->
  putBuffer start xs old (address x) = old (address x).
Proof.
  intros Fit Away. unfold putBuffer. rewrite address_value by exact Fit. rewrite Nat2Z.id. cbv zeta.
  destruct (x <? start) eqn:Test; [reflexivity|].
  apply Nat.ltb_ge in Test. rewrite (proj2 (nth_error_None xs (x-start)) ltac:(lia)).
  reflexivity.
Qed.

Definition blank base size sp (old : memory) (a : word) :=
  let x := Z.to_nat (U a) in
  if ((base <=? x) && (x <? base+size) || (sp-24 <=? x) && (x <? sp+8))%bool
  then Some (B 0) else old a.

Lemma blank_byte base size sp old x :
  (Z.of_nat x < wordModulus)%Z ->
  (base <= x < base+size \/ sp-24 <= x < sp+8) ->
  blank base size sp old (address x) = Some (B 0).
Proof.
  intros Fit Where. unfold blank. rewrite address_value by exact Fit. rewrite Nat2Z.id. cbv zeta.
  assert (Test : ((base <=? x) && (x <? base+size) || (sp-24 <=? x) && (x <? sp+8))%bool = true).
  { rewrite Bool.orb_true_iff, !Bool.andb_true_iff, !Nat.leb_le, !Nat.ltb_lt. exact Where. }
  now rewrite Test.
Qed.

Definition buffers base size ip pp sp input pins old :=
  putBuffer pp pins (putBuffer ip input (blank base size sp old)).
Definition callData base size ip pp sp input pins target d :=
  Data (fun r => match r with
    | RDI => address ip | RSI => address (List.length input)
    | RDX => address pp | RCX => address (List.length pins)
    | R8 => address base | R9 => address size | RSP => address sp
    | _ => regs d r
    end) (status d)
    (store 8 (buffers base size ip pp sp input pins (dmem d)) (address sp) (U target))
    (zmms d).

Lemma below_return m sp target x :
  (Z.of_nat (sp+8) < wordModulus)%Z -> x < sp ->
  store 8 m (address sp) (U target) (address x) = m (address x).
Proof.
  intros Fit Before. apply store_word_frame. intros j Bound.
  rewrite address_offset. intro Equal. apply (f_equal U) in Equal.
  rewrite !address_value in Equal by lia. lia.
Qed.

Theorem buffer_call bias base size ip pp sp input pins target d :
  (2642696 + bias <= Z.of_nat base)%Z ->
  base + size <= ip -> ip + List.length input <= pp ->
  pp + List.length pins + 24 <= sp -> (Z.of_nat (sp+8) < wordModulus)%Z ->
  separated bias base size ip (List.length input) pp (List.length pins) sp /\
  AbiCall base size ip pp sp input pins target
    (callData base size ip pp sp input pins target d).
Proof.
  intros Image Region Input Pins Top.
  split.
  { intros x At. unfold AbiAddress in At. right. rewrite address_value by lia. lia. }
  unfold callData. constructor; cbn [regs dmem].
  - constructor; reflexivity.
  - reflexivity.
  - reflexivity.
  - intros i b Read. assert (i < List.length input) by
      (apply nth_error_Some; rewrite Read; discriminate).
    rewrite below_return by lia. unfold buffers. rewrite buffer_outside by lia.
    apply buffer_byte; [lia|exact Read].
  - intros i b Read. assert (i < List.length pins) by
      (apply nth_error_Some; rewrite Read; discriminate).
    rewrite below_return by lia. unfold buffers. apply buffer_byte; [lia|exact Read].
  - intros x At. rewrite below_return by lia. unfold buffers.
    rewrite !buffer_outside by lia. apply blank_byte; lia.
  - lia.
  - lia.
  - lia.
  - intros x At. lia.
  - intros x At. lia.
  - intros x At. lia.
  - apply load_store_word.
  - intros x At. split; [|lia]. apply store_ownership.
    exists (B 0). unfold buffers. rewrite !buffer_outside by lia. apply blank_byte; lia.
  - lia.
  - exact Top.
Qed.

End AguaLBufferCall.
Print Assumptions AguaLBufferCall.buffer_call.
