(** Both Copy8W descriptors use the same sequence. Check the count
    before subtraction, so the last legal index cannot wrap around. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64CheckAPinBytes
  X64RomNamesHead X64RomNameBytes X64RomNameHead X64PresizeGroups
  X64RomBlock X64RomBlockOps X64NanonResumeNumeric X64RomCopyPrepBytes AguaLCompilerLeaf.
Import X64Words X64 X64Proofs X64Memory X64CheckAPinBytes
  X64RomNamesHead X64RomNameBytes X64RomNameHead X64PresizeGroups
  X64RomBlock X64RomBlockOps X64NanonResumeNumeric X64RomCopyPrepBytes AguaLCompilerLeaf.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomCopyWindow.
Local Opaque load X64.store resume.

Definition windowFirst d len count := cmpAcc (setReg d RAX len) count.
Definition windowRoom d len count :=
  let t := windowFirst d len count in
  setReg (setFlags t (subFlags len count (sub len count))) RAX (sub len count).
Definition windowLast d len count pos := cmpAcc (windowRoom d len count) pos.

Record Retained d e : Prop := {
  win_same : Unchanged d e;
  win_next : regs e RDI = regs d RDI;
  win_src : regs e RCX = regs d RCX;
  win_dst : regs e RDX = regs d RDX
}.

Lemma window_retained d len count pos :
  Retained d (windowLast d len count pos).
Proof. constructor; [constructor; reflexivity|reflexivity|reflexivity|reflexivity]. Qed.

Lemma unsigned_parts len count pos :
  U pos + U count <= U len ->
  test CB (subFlags len count (sub len count)) = false /\
  test CB (subFlags (sub len count) pos (sub (sub len count) pos)) = false.
Proof.
  intro Bound. rewrite !cmp_unsigned_below.
  pose proof (U_range pos). pose proof (U_range count). pose proof (U_range len).
  split; apply Z.ltb_ge; [lia|].
  rewrite sub_unsigned, Z.mod_small by lia. lia.
Qed.

Lemma subtract_slot {c b i n Q j} d len count :
  BlockRow c b i 5 (W 0) (Bin Sub (Reg RAX) (RM (Mem (localAddr j)))) ->
  BlockImage c b (dmem d) -> NameSlot d j count ->
  resume n Q (State (windowRoom d len count) (romNameOffset b (i+5))) ->
  resume (Datatypes.S n) Q (State (windowFirst d len count) (romNameOffset b i)).
Proof.
  intros Row Image Slot Next.
  eapply (block_step (windowFirst d len count) Row Image).
  cbn [interp]. rewrite memory_operand. apply readMem_wp. exists (U count).
  split; [exact (slot_value Slot)|]. rewrite W_U, readReg64, writeReg64. exact Next.
Qed.

Lemma range_steps {c b i n Q addrLen j k err1 err2} d len count pos :
  BlockRow c b i 7 (W 0) (Mov64 (Reg RAX) (RM (Mem addrLen))) ->
  BlockRow c b (i+7) 5 (W 0) (cmpLocal j) ->
  BlockRow c b (i+12) 6 err1 (JumpIf CB EmptyString) ->
  BlockRow c b (i+18) 5 (W 0) (Bin Sub (Reg RAX) (RM (Mem (localAddr j)))) ->
  BlockRow c b (i+23) 5 (W 0) (cmpLocal k) ->
  BlockRow c b (i+28) 6 err2 (JumpIf CB EmptyString) ->
  BlockImage c b (dmem d) ->
  load 8 (dmem d) (addr d addrLen) = Some (U len) ->
  NameSlot d j count -> NameSlot d k pos -> U pos + U count <= U len ->
  (forall t, Retained d t -> resume n Q (State t (romNameOffset b (i+34)))) ->
  resume (6+n) Q (State d (romNameOffset b i)).
Proof.
  intros LenRow CmpCount CheckCount SubRow CmpPos CheckPos Image Length Size Index Fit Next.
  destruct (unsigned_parts len count pos Fit) as [A B].
  replace (i+12)%nat with (i+7+5)%nat in CheckCount by lia.
  replace (i+18)%nat with (i+7+5+6)%nat in SubRow by lia.
  replace (i+23)%nat with (i+7+5+6+5)%nat in CmpPos by lia.
  replace (i+28)%nat with (i+7+5+6+5+5)%nat in CheckPos by lia.
  replace (i+34)%nat with (i+7+5+6+5+5+6)%nat in Next by lia.
  eapply (get_mem d len LenRow Image Length).
  eapply (cmp_slot (setReg d RAX len) count CmpCount Image Size).
  eapply (fall (windowFirst d len count) CheckCount Image A).
  eapply (subtract_slot d len count SubRow Image Size).
  eapply (cmp_slot (windowRoom d len count) pos CmpPos Image Index).
  eapply (fall (windowLast d len count pos) CheckPos Image B).
  exact (Next _ (window_retained d len count pos)).
Qed.

End X64RomCopyWindow.
