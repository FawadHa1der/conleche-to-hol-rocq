(** Numeric instructions for a returned-handle test followed by a
    nullary or unary call. The optional argument is read from the
    spilled word, not from RAX, which now holds the width limit. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Proofs X64Memory X64CallHoare
  X64CheckAPinStart X64CheckAPinBytes X64CheckerCallBytes X64RomNamesHead
  X64RomBlockOps X64NanonResumeNumeric X64ReservedRows X64ReservedSlots X64ReservedEntry
  AguaLCompilerFuel.
Import X64Words X64 X64Proofs X64Memory X64CallHoare X64CheckAPinStart
  X64CheckAPinBytes X64CheckerCallBytes X64RomNamesHead X64RomBlockOps
  X64NanonResumeNumeric X64ReservedRows X64ReservedSlots X64ReservedEntry
  AguaLCompilerFuel.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64ReservedSteps.
Local Opaque load X64.store resume.

Definition guardNext b p d :=
  if 4294967296 <=? U (regs d RAX) then pinErrorPC b else offset p 26.

Lemma guard_steps b p xs j d n Q :
  GuardRows b p xs j -> Slice p xs (dmem d) -> slotOwned d j ->
  Slice p xs (dmem (slotSaved d j)) ->
  resume n Q (State (capChecked d j) (guardNext b p d)) ->
  resume (4+n) Q (State d p).
Proof.
  intros [Save Limit Cmp Branch] Before Own Image Next.
  rewrite <- (offset_zero p).
  eapply (reserved_step d Save Before).
  cbn [putLocal interp readOp]. rewrite readReg64. cbn [writeRM].
  rewrite local_address. apply writeMem_wp. split; [exact Own|]. cbn [All].
  eapply (reserved_step (slotSaved d j) Limit Image).
  cbn [interp readOp]. rewrite writeReg64. cbn [All].
  eapply (reserved_step (capRegister d j) Cmp Image).
  cbn [cmpLocal interp]. rewrite readReg64. cbn [readOp readRM].
  apply readMem_wp. exists (U (regs d RAX)).
  split.
  - apply slot_value. exact (saved_slot d j (capRegister d j) j (regs d RAX)
      eq_refl eq_refl (name_slot_store d j (regs d RAX))).
  - rewrite W_U. cbn [All].
    eapply (reserved_step (capChecked d j) Branch Image).
    cbn [interp]. rewrite guard_flag. unfold guardNext in Next.
    destruct (4294967296 <=? U (regs d RAX)); exact Next.
Qed.

Definition argsSteps (reload : bool) := if reload then 5%nat else 4%nat.

Lemma handle_steps b p xs j reload dest d n Q :
  CallRows b p xs j reload dest -> Slice p xs (dmem d) -> slotOwned d j ->
  Slice p xs (dmem (slotSaved d j)) -> U (regs d RAX) < 4294967296 ->
  resume n Q (State (argReady d j reload) (offset p (fuelAt reload))) ->
  resume (argsSteps reload+n) Q (State d p).
Proof.
  intros [Guard Arg _ _ _] Before Own Image Valid Next.
  destruct reload.
  - eapply (guard_steps b p xs j d (1+n) Q Guard Before Own Image).
    unfold guardNext. rewrite (proj2 (Z.leb_gt _ _) Valid).
    eapply (reserved_step (capChecked d j) (Arg eq_refl) Image).
    cbn [getLocal interp readOp readRM]. apply readMem_wp. exists (U (regs d RAX)).
    split; [exact (slot_value (current_slot d j))|]. rewrite W_U, writeReg64. exact Next.
  - eapply (guard_steps b p xs j d n Q Guard Before Own Image).
    unfold guardNext. rewrite (proj2 (Z.leb_gt _ _) Valid). exact Next.
Qed.

Definition burnNext b p reload d :=
  if Z.eqb (U (regs d R14)) 0 then exhaustedPC b else offset p (fuelAt reload+4+6).

Lemma checked_steps b p xs j reload dest d n Q :
  CallRows b p xs j reload dest -> Slice p xs (dmem d) -> slotOwned d j ->
  Slice p xs (dmem (slotSaved d j)) -> U (regs d RAX) < 4294967296 ->
  resume n Q (State (fuelChecked d j reload) (burnNext b p reload d)) ->
  resume (burnedSteps reload+n) Q (State d p).
Proof.
  intros Rows Before Own Image Valid Next.
  replace (burnedSteps reload+n)%nat with (argsSteps reload+(2+n))%nat
    by (destruct reload; reflexivity).
  eapply (handle_steps b p xs j reload dest d (2+n) Q Rows Before Own Image Valid).
  destruct Rows as [_ _ Sub Branch _].
  assert (Args : Slice p xs (dmem (argReady d j reload))) by (destruct reload; exact Image).
  eapply (reserved_step (argReady d j reload) Sub Args).
  cbn [interp readOp]. rewrite readReg64, writeReg64. cbn [All].
  eapply (reserved_step (fuelChecked d j reload) Branch Args).
  cbn [interp]. rewrite fuel_flag. unfold burnNext in Next.
  destruct (Z.eqb (U (regs d R14)) 0); exact Next.
Qed.

Lemma entered_steps b p xs j reload dest d n Q :
  CallRows b p xs j reload dest -> Slice p xs (dmem d) -> slotOwned d j ->
  Slice p xs (dmem (slotSaved d j)) -> U (regs d RAX) < 4294967296 ->
  0 < U (regs d R14) ->
  (exists old, load 8 (dmem (fuelChecked d j reload)) (callSP (fuelChecked d j reload)) = Some old) ->
  resume n Q (entered j reload dest (nextPC p reload) d) ->
  resume (Datatypes.S (burnedSteps reload)+n) Q (State d p).
Proof.
  intros Rows Before Own Image Valid Pos CallOwn Next.
  replace (Datatypes.S (burnedSteps reload)+n)%nat with (burnedSteps reload+(1+n))%nat by lia.
  eapply (checked_steps b p xs j reload dest d (1+n) Q Rows Before Own Image Valid).
  unfold burnNext. rewrite (proj2 (Z.eqb_neq (U (regs d R14)) 0) ltac:(lia)).
  destruct Rows as [_ _ _ _ Call].
  assert (Code : Slice p xs (dmem (fuelChecked d j reload))) by (destruct reload; exact Image).
  eapply (reserved_step (fuelChecked d j reload) Call Code).
  cbn [interp]. exact (call_write (resume n Q) (fuelChecked d j reload) (nextPC p reload)
    dest CallOwn Next).
Qed.

End X64ReservedSteps.
