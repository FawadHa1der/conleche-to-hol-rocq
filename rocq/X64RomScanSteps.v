(** Execute the seven-instruction character loop twice and the four
    instructions that save, reload and check the scan index. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64CheckAPinStart
  X64RomNamesHead X64RomNameBytes X64RomBlock X64RomBlockOps X64RomBlockFrame
  X64RomScanBytes X64RomScanReads X64NanonResumeNumeric.
Import X64Words X64 X64Proofs X64Memory X64CheckAPinStart
  X64RomNamesHead X64RomNameBytes X64RomBlock X64RomBlockOps X64RomBlockFrame
  X64RomScanBytes X64RomScanReads X64NanonResumeNumeric.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64RomScanSteps.
Local Lemma resume_finished (s : X64.state) : resume 0 (fun v => v = s) s.
Proof. reflexivity. Qed.
Local Opaque resume X64.store load.

Lemma get_byte {c b i width n Q r a} d ch :
  BlockRow c b i width (W 0) (MovZX8 r a) -> BlockImage c b (dmem d) ->
  load 1 (dmem d) (addr d a) = Some (UB ch) ->
  resume n Q (State (setReg d r (W (UB ch))) (romNameOffset b (i+width))) ->
  resume (Datatypes.S n) Q (State d (romNameOffset b i)).
Proof.
  intros Row Image Read Next. eapply (block_step d Row Image).
  cbn [interp]. apply readMem_wp. exists (UB ch). exact (conj Read Next).
Qed.

Definition savedClass d ch := setReg (savedChar d ch) RDX (W 0).
Definition classTest d ch := setFlags (savedClass d ch) (subFlags (W 0) (W 0) (W 0)).
Definition charNext d ch := cmpAcc (addAcc (classTest d ch) (W 1)) (W 12).
Definition afterChar b d ch :=
  if test CB (status (charNext d ch)) then romNameOffset b 412 else romNameOffset b 443.

Lemma char_index {d ch} i : regs d RAX = i -> regs (charNext d ch) RAX = add (W 1) i.
Proof. intro Index. change (add (W 1) (regs d RAX) = add (W 1) i). now rewrite Index. Qed.

Local Lemma cmp_acc_below d v :
  test CB (status (cmpAcc d v)) = (U (regs (cmpAcc d v) RAX) <? U v).
Proof. exact (cmp_unsigned_below (regs d RAX) v). Qed.

Lemma char_branch {d} b ch i :
  regs d RAX = i ->
  afterChar b d ch = if U (add (W 1) i) <? 12 then romNameOffset b 412 else romNameOffset b 443.
Proof.
  intro Index. unfold afterChar.
  unfold charNext. rewrite cmp_acc_below. fold (charNext d ch).
  rewrite (@char_index d ch i Index). reflexivity.
Qed.

Local Lemma loop_jump b d n Q :
  BlockImage scanBlock b (dmem d) ->
  resume n Q (State d (if test CB (status d)
                       then romNameOffset b 412 else romNameOffset b 443)) ->
  resume (Datatypes.S n) Q (State d (romNameOffset b 441)).
Proof.
  intros Image Next. eapply (block_step d (op_441 b) Image).
  cbn [interp]. destruct (test CB (status d)); exact Next.
Qed.

Local Lemma char_tail b d n Q :
  BlockImage scanBlock b (dmem d) -> NameSlot d 12 (W 12) ->
  let t := cmpAcc (addAcc d (W 1)) (W 12) in
  resume n Q (State t (if test CB (status t)
                       then romNameOffset b 412 else romNameOffset b 443)) ->
  resume (3+n) Q (State d (romNameOffset b 432)).
Proof.
  intros Image EndWord t Next.
  eapply (sum_imm d (op_432 b) Image).
  eapply (cmp_slot (addAcc d (W 1)) (W 12) (op_436 b) Image EndWord).
  exact (loop_jump b t n Q Image Next).
Qed.

Local Lemma class_slot d ch :
  NameSlot d 12 (W 12) -> NameSlot (classTest d ch) 12 (W 12).
Proof. exact (fun H => H). Qed.

Local Opaque cmpAcc addAcc.

Lemma one_char b d ch n Q :
  BlockImage scanBlock b (dmem d) -> CharReads d ch -> NameSlot d 12 (W 12) ->
  resume n Q (State (charNext d ch) (afterChar b d ch)) ->
  resume (7+n) Q (State d (romNameOffset b 412)).
Proof.
  intros Image [Byte Classification] EndWord Next.
  eapply (get_byte d ch (op_412 b) Image Byte).
  eapply (get_byte (savedChar d ch) (B 0) (op_417 b) Image Classification).
  eapply (block_step (savedClass d ch) (op_426 b) Image).
  cbn [interp]. rewrite readReg64. cbn [readOp All].
  eapply (fall (classTest d ch) (op_430 b) Image eq_refl).
  exact (char_tail b (classTest d ch) n Q Image (class_slot d ch EndWord) Next).
Qed.

Local Transparent cmpAcc addAcc.

Definition afterE d := charNext d (B 69).
Definition afterEq d := charNext (afterE d) (B 113).
Definition scanSpill d := pinWrite d 72 (W 12).
Definition scanCheck d := cmpAcc (setReg (scanSpill d) RAX (W 12)) (W 12).

Lemma two_chars b d n Q :
  BlockImage scanBlock b (dmem d) -> regs d RAX = W 10 -> NameSlot d 12 (W 12) ->
  CharReads d (B 69) -> CharReads (afterE d) (B 113) ->
  resume n Q (State (afterEq d) (romNameOffset b 443)) ->
  resume (14+n) Q (State d (romNameOffset b 412)).
Proof.
  intros Image Index EndWord E q Next.
  assert (Second : regs (afterE d) RAX = W 11) by exact (@char_index d (B 69) _ Index).
  eapply (one_char b d (B 69) (7+n)%nat Q Image E EndWord).
  rewrite (char_branch b (B 69) _ Index).
  eapply (one_char b (afterE d) (B 113) n Q Image q EndWord).
  rewrite (char_branch b (B 113) _ Second). exact Next.
Qed.

Lemma scan_spill b d :
  BlockImage scanBlock b (dmem d) -> regs d RAX = W 12 -> OwnedSlot d 9 ->
  BlockImage scanBlock b (dmem (scanSpill d)) -> NameSlot (scanSpill d) 9 (W 12) ->
  NameSlot (scanSpill d) 12 (W 12) ->
  resume 4 (fun s => s = State (scanCheck d) (romNameOffset b 470))
    (State d (romNameOffset b 443)).
Proof.
  intros Image Index Owned Kept Slot EndWord.
  eapply (set_slot d (W 12) (op_443 b) Image Index Owned).
  eapply (get_slot (scanSpill d) (W 12) (op_448 b) Kept Slot).
  eapply (cmp_slot (setReg (scanSpill d) RAX (W 12)) (W 12) (op_453 b) Kept EndWord).
  eapply (take (scanCheck d) (op_458 b) Kept eq_refl).
  exact (resume_finished (State (scanCheck d) (romNameOffset b 470))).
Qed.

End X64RomScanSteps.
