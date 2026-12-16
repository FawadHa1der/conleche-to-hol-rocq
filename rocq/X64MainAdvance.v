(** Loop update in the inlined advise_huge.  The two ADDs advance the bounds,
    and DEC and JE test the remaining count.  Preserve CF on DEC and retain
    every previously successful pltExecute step. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64Proofs X64SetupStoreBytes
  X64NumericDecode X64NumericExecution X64ExecutionBound X64DecodeRM
  X64MainMoves X64ELFMapping X64OutputExecution X64OutputSteps X64OutputFrame
  X64CallerExecution X64PLTExecution.
Import ListNotations X64Words X64 X64Memory X64Proofs X64SetupStoreBytes
  X64NumericDecode X64NumericExecution X64ExecutionBound X64DecodeRM
  X64MainMoves X64ELFMapping X64OutputExecution X64OutputSteps X64OutputFrame
  X64CallerExecution X64PLTExecution.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainAdvance.

Definition highNext := [B 77; B 1; B 229].
Definition lowNext := [B 76; B 1; B 227].
Definition decCount := [B 72; B 255; B 205].
Definition jumpDone := [B 116; B 44].
Definition updateText := highNext ++ lowNext ++ decCount ++ jumpDone.
Definition AdvanceAt m b := BytesAt m (site b 1498816) updateText.

Lemma update_size : Z.of_nat (List.length updateText) = 11.
Proof. reflexivity. Qed.

Lemma update_loaded f b m :
  ImageAt f b m -> FileAt f 1494720 updateText -> AdvanceAt m b.
Proof.
  intros Image Code. refine (to_bytes f b m 1498816 1494720 updateText Image Code _).
  intros i Bound. pose proof update_size. unfold Offsets. lia.
Qed.

(** REX.W = 0x48, opcode 0xff, ModRM /1 register form only. *)
Definition decodeDec (xs : list byte) :=
  match xs with
  | prefix :: op :: args =>
    if (UB prefix =? 72) && (UB op =? 255) then
      match decodeRM 72 args with
      | Some (RCX, Reg r, 1%nat) => Some r
      | _ => None
      end
    else None
  | _ => None
  end.

Definition decremented d r :=
  let old := regs d r in
  let v := sub old (W 1) in
  let f := subFlags old (W 1) v in
  let flags' := Flags (cf (status d)) (pf f) (af f) (zf f) (sf f) (ofl f) in
  setReg (setFlags d flags') r v.

Lemma dec_keeps_carry d r :
  cf (status (decremented d r)) = cf (status d).
Proof. reflexivity. Qed.

Definition loopExecute s :=
  match pltExecute s with
  | Invalid =>
    let p := pc s in let d := machine s in
    match decodeDec (currentBytes (dmem d) p 15) with
    | Some r => let n := offset p 3 in ExecAccess p n (Done (State (decremented d r) n))
    | None => Invalid
    end
  | original => original
  end.

Lemma lift_plt_step s bits result :
  choose (pltExecute s) bits = Some result ->
  choose (loopExecute s) bits = Some result.
Proof.
  unfold loopExecute. destruct (pltExecute s); try discriminate; exact (fun H => H).
Qed.

Theorem lift_plt n : forall s bits result,
  drive pltExecute n s bits = Some result ->
  drive loopExecute n s bits = Some result.
Proof.
  induction n as [|n IH]; intros s bits result Run; [exact Run|].
  cbn [drive] in Run |- *.
  destruct (choose (pltExecute s) bits) as [[next rest]|] eqn:Choice; [|discriminate].
  rewrite (lift_plt_step _ _ _ Choice). exact (IH _ _ _ Run).
Qed.

Lemma lift_original n s bits result :
  drive outputExecute n s bits = Some result ->
  drive loopExecute n s bits = Some result.
Proof. intro Run. apply lift_plt, lift_caller, lift_output. exact Run. Qed.

Definition advanceReg d r :=
  let a := regs d R12 in let v := add a (regs d r) in
  setReg (setFlags d (addFlags a (regs d r) v)) r v.
Definition pointers d := advanceReg (advanceReg d R13) RBX.
Definition advanced d := decremented (pointers d) RBP.

Local Opaque W U add sub.

Lemma add_slot b a k d bits xs r :
  (List.length xs <= 15)%nat -> a + 3 = k ->
  (forall suffix, numericDecode (site b a) (xs ++ suffix) =
    Some (Bin Add (Reg r) (RM (Reg R12)),3%nat)) ->
  BytesAt (dmem d) (site b a) xs ->
  Step b a d bits k (advanceReg d r) bits.
Proof.
  intros Width Next Decode Code.
  refine (regular_step b a k d bits xs _ 3 _ _ Width Next Decode _ Code).
  intro. cbn [interp readOp]. rewrite !readReg64, writeReg64. reflexivity.
Qed.

Lemma pointers_step b d bits :
  AdvanceAt (dmem d) b ->
  drive outputExecute 2 (State d (site b 1498816)) bits =
    Some (State (pointers d) (site b 1498822),bits).
Proof.
  intro Code.
  pose proof (add_slot b 1498816 1498819 d bits highNext R13
    ltac:(cbn [highNext List.length]; lia) eq_refl ltac:(intro; reflexivity)
    (subbytes _ b 1498816 updateText 0 highNext eq_refl Code)) as A.
  pose proof (add_slot b 1498819 1498822 (advanceReg d R13) bits lowNext RBX
    ltac:(cbn [lowNext List.length]; lia) eq_refl ltac:(intro; reflexivity)
    (subbytes _ b 1498816 updateText 3 lowNext eq_refl Code)) as B1.
  refine (link _ _ _ _ _ _ _ 1 _ _ A _).
  exact (link _ _ _ _ _ _ _ 0 _ _ B1 eq_refl).
Qed.

Lemma dec_step b d bits :
  BytesAt (dmem d) (site b 1498822) decCount ->
  choose (loopExecute (State d (site b 1498822))) bits =
    Some (State (decremented d RBP) (site b 1498825),bits).
Proof.
  intro Code.
  destruct (current_prefix 15 _ _ _ Code ltac:(cbn [decCount List.length]; lia))
    as [suffix Window].
  set (xs := decCount ++ suffix).
  assert (Old : numericDecode (site b 1498822) xs = None) by reflexivity.
  assert (Extra : decodeExtra xs = None) by reflexivity.
  assert (Cmp : decodeCompare xs = None) by reflexivity.
  assert (NoJump : indirect xs = None) by reflexivity.
  assert (Decode : decodeDec xs = Some RBP) by reflexivity.
  assert (Unsupported : callerExecute (State d (site b 1498822)) = Invalid).
  { unfold callerExecute, outputExecute. cbn [machine pc].
    rewrite Window. fold xs. rewrite Old, Extra. cbn [machine pc].
    try rewrite Window. try fold xs. now rewrite Cmp. }
  assert (Miss : pltExecute (State d (site b 1498822)) = Invalid).
  { unfold pltExecute. rewrite Unsupported. cbn [machine pc]. rewrite Window.
    fold xs. now rewrite NoJump. }
  unfold loopExecute. rewrite Miss. cbn [machine pc]. rewrite Window. fold xs.
  rewrite Decode, (advance b 1498822 3 1498825 eq_refl). reflexivity.
Qed.

Lemma done_step b d bits :
  BytesAt (dmem d) (site b 1498825) jumpDone ->
  Step b 1498825 d bits (if test CE (status d) then 1498871 else 1498827) d bits.
Proof.
  intro Code. refine (conditional b 1498825 1498827 1498871 44 d bits jumpDone CE
    _ eq_refl eq_refl _ _ Code).
  - cbn [jumpDone List.length]. lia.
  - intro. reflexivity.
  - intro suffix. set (p := site b 1498825).
    change ((if X64Words.eqb (add (offset p 2) (W 44)) (add (offset p 2) (W 44))
      then Some (JumpIf CE EmptyString,2%nat) else None) = Some (JumpIf CE EmptyString,2%nat)).
    now rewrite X64Words.eqb_refl.
Qed.

Theorem update b d bits :
  AdvanceAt (dmem d) b ->
  drive loopExecute 4 (State d (site b 1498816)) bits =
    Some (State (advanced d)
      (site b (if U (regs d RBP) =? 1 then 1498871 else 1498827)),bits).
Proof.
  intro Code.
  pose proof (lift_original _ _ _ _ (pointers_step b d bits Code)) as First.
  pose proof (dec_step b (pointers d) bits
    (subbytes _ b 1498816 updateText 6 decCount eq_refl Code)) as Dec.
  pose proof (done_step b (advanced d) bits
    (subbytes _ b 1498816 updateText 9 jumpDone eq_refl Code)) as Branch.
  assert (Zero : test CE (status (advanced d)) = (U (regs d RBP) =? 1)).
  { change (zf (subFlags (regs d RBP) (W 1) (sub (regs d RBP) (W 1))) =
      (U (regs d RBP) =? 1)).
    rewrite sub_zero_equal, U_W. reflexivity. }
  rewrite Zero in Branch.
  assert (Last : drive outputExecute 1 (State (advanced d) (site b 1498825)) bits =
    Some (State (advanced d)
      (site b (if U (regs d RBP) =? 1 then 1498871 else 1498827)),bits)).
  { exact (link _ _ _ _ _ _ _ 0 _ _ Branch eq_refl). }
  refine (X64MainMoves.drive_more loopExecute 2 2 _ _ _ _ _ _ First _).
  cbn [drive]. rewrite Dec.
  exact (lift_original _ _ _ _ Last).
Qed.

End X64MainAdvance.
Print Assumptions X64MainAdvance.lift_plt X64MainAdvance.dec_keeps_carry X64MainAdvance.update.
