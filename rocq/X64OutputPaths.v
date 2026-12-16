(** Post-JE classification and the three non-tagged output calls.
    The tagged path stops at the first MOV into EAX. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64MemoryFrames X64Proofs X64CallHoare
  X64SetupStoreBytes X64NumericDecode X64NumericExecution X64ExecutionBound X64DecodeRM
  X64DecodeChecker X64MainMoves X64PrintGuard X64OutputExecution X64OutputSteps X64OutputBytes
  X64OutputCalls X64OutputDispatch.
Import ListNotations X64Words X64 X64Memory X64MemoryFrames X64Proofs X64CallHoare
  X64SetupStoreBytes X64NumericDecode X64NumericExecution X64ExecutionBound X64DecodeRM
  X64DecodeChecker X64MainMoves X64PrintGuard X64OutputExecution X64OutputSteps X64OutputBytes
  X64OutputCalls X64OutputDispatch.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64OutputPaths.

Definition okArgs b d bits :=
  let a := setReg d RAX (site b 4713) in
  let v := setReg a RSI (regs a RDI) in
  zeroState (setReg v RDI (regs v RAX)) bits.

Lemma move64 b p k d bits xs dst src :
  p + 3 = k ->
  (forall suffix, numericDecode (site b p) (xs ++ suffix) =
    Some (Mov64 (Reg dst) (RM (Reg src)),3%nat)) ->
  BytesAt (dmem d) (site b p) xs -> (List.length xs <= 15)%nat ->
  Step b p d bits k (setReg d dst (regs d src)) bits.
Proof.
  intros Next Decode Code Width. unfold Step. apply lift_step.
  rewrite <- (advance b p 3 k Next). exact (move_step _ _ _ _ _ _ Decode Code Width).
Qed.

Lemma send_Ok b d bits : Loaded (dmem d) b -> Ready d ->
  drive outputExecute 5 (State d (site b 1499838)) bits =
    Some (State (callState (okArgs b d bits) (site b 1499858)) (site b 2633456),skip bits).
Proof.
  intros Code Slot. pose proof (run_formatOk b d bits Code) as Format.
  set (a := setReg d RAX (site b 4713)).
  set (v := setReg a RSI (regs a RDI)).
  set (f := setReg v RDI (regs v RAX)).
  pose proof (move64 b 1499845 1499848 a bits valueArg RSI RDI eq_refl
    ltac:(intro; reflexivity) (at_valueArg _ _ Code) ltac:(cbn [valueArg List.length]; lia)) as Arg.
  pose proof (move64 b 1499848 1499851 v bits formatArg RDI RAX eq_refl
    ltac:(intro; reflexivity) (at_formatArg _ _ Code) ltac:(cbn [formatArg List.length]; lia)) as Fmt.
  pose proof (clear_step b 1499851 1499853 f bits eq_refl (at_clearOk _ _ Code)) as Zero.
  pose proof (run_callOk b (zeroState f bits) (skip bits) Code Slot) as Call.
  unfold Step in Format, Arg, Fmt, Zero, Call.
  cbn [drive]. rewrite Format. fold a. rewrite Arg. fold v. rewrite Fmt. fold f.
  rewrite Zero, Call. reflexivity.
Qed.

Definition otherStart d bits := tested (compared d RSI 1) RSI bits.

Lemma dispatchResource b d bits :
  Loaded (dmem d) b ->
  drive outputExecute 2 (State d (site b 1499827)) bits =
    Some (State (compared d RSI 1)
      (site b (if X64Words.eqb (regs d RSI) (W 1) then 1499879 else 1499833)),bits).
Proof.
  intro Code. pose proof (run_compareResource b d bits Code) as Cmp.
  pose proof (run_branchResource b (compared d RSI 1) bits Code) as Branch.
  assert (Take : test CE (status (compared d RSI 1)) = X64Words.eqb (regs d RSI) (W 1))
    by exact (cmp_equal (regs d RSI) (W 1)).
  unfold Step in Cmp, Branch. rewrite Take in Branch.
  cbn [drive]. rewrite Cmp, Branch. reflexivity.
Qed.

Lemma dispatchOther b d bits : Loaded (dmem d) b ->
  drive outputExecute 2 (State d (site b 1499833)) bits =
    Some (State (tested d RSI bits)
      (site b (if X64Words.eqb (regs d RSI) (W 0) then 1499838 else 1499896)),skip bits).
Proof.
  intro Code. pose proof (run_testStatus b d bits Code) as Test.
  pose proof (run_branchTagged b (tested d RSI bits) (skip bits) Code) as Branch.
  assert (Take : test CNE (status (tested d RSI bits)) = negb (X64Words.eqb (regs d RSI) (W 0)))
    by reflexivity.
  unfold Step in Test, Branch. rewrite Take in Branch.
  cbn [drive]. rewrite Test, Branch. destruct (X64Words.eqb (regs d RSI) (W 0)); reflexivity.
Qed.

(** Both the CALL and the stack return word are observable at the PLT. *)
Definition OutputAt b target ret fmt before after :=
  pc after = site b target /\ regs (machine after) RDI = site b fmt /\
  regs (machine after) RSP = callSP before /\
  load 8 (dmem (machine after)) (callSP before) = Some (U (site b ret)) /\
  dmem (machine after) = store 8 (dmem before) (callSP before) (U (site b ret)).

Lemma output_at b target ret fmt d args :
  regs args RDI = site b fmt -> regs args RSP = regs d RSP -> dmem args = dmem d ->
  OutputAt b target ret fmt d (State (callState args (site b ret)) (site b target)).
Proof.
  intros Arg Stack Mem. unfold OutputAt. cbn [machine pc]. split; [reflexivity|].
  split; [rewrite call_register by discriminate; exact Arg|].
  assert (SP : regs (callState args (site b ret)) RSP = callSP d).
  { rewrite call_stack. unfold callSP. now rewrite Stack. }
  split; [exact SP|]. split.
  - rewrite <- SP. apply call_return_word.
  - change (store 8 (dmem args) (callSP args) (U (site b ret)) = store 8 (dmem d) (callSP d) (U (site b ret))).
    unfold callSP. now rewrite Stack,Mem.
Qed.

Theorem accept_output b d bits :
  Loaded (dmem d) b -> Ready d -> accepted (regs d RDI) (regs d RSI) = true ->
  exists after, drive outputExecute 2
    (State d (destination b (regs d RDI) (regs d RSI))) bits = Some (after,bits) /\
    OutputAt b 2633632 1499875 10639 d after.
Proof.
  intros Code Slot Take. unfold destination. rewrite Take.
  eexists. split; [exact (send_Accept b d bits Code Slot)|].
  apply output_at; reflexivity.
Qed.

Theorem resource_output b d bits :
  Loaded (dmem d) b -> Ready d -> accepted (regs d RDI) (regs d RSI) = false ->
  regs d RSI = W 1 ->
  exists after, drive outputExecute 4
    (State d (destination b (regs d RDI) (regs d RSI))) bits = Some (after,bits) /\
    OutputAt b 2633632 1499891 11070 d after.
Proof.
  intros Code Slot NotAccept Resource. unfold destination. rewrite NotAccept.
  pose proof (dispatchResource b d bits Code) as First.
  rewrite Resource, X64Words.eqb_refl in First.
  pose proof (send_Resource b (compared d RSI 1) bits Code Slot) as Last.
  eexists. split; [exact (drive_more _ _ _ _ _ _ _ _ _ First Last)|].
  apply output_at; reflexivity.
Qed.

Lemma nonresource b d bits :
  Loaded (dmem d) b -> accepted (regs d RDI) (regs d RSI) = false -> regs d RSI <> W 1 ->
  drive outputExecute 4 (State d (destination b (regs d RDI) (regs d RSI))) bits =
    Some (State (otherStart d bits)
      (site b (if X64Words.eqb (regs d RSI) (W 0) then 1499838 else 1499896)),skip bits).
Proof.
  intros Code NotAccept Live. unfold destination. rewrite NotAccept.
  pose proof (dispatchResource b d bits Code) as First.
  rewrite (proj2 (X64Words.eqb_false _ _) Live) in First.
  exact (drive_more _ _ _ _ _ _ _ _ _ First (dispatchOther b (compared d RSI 1) bits Code)).
Qed.

Theorem ok_output b d bits :
  Loaded (dmem d) b -> Ready d -> accepted (regs d RDI) (regs d RSI) = false ->
  regs d RSI <> W 1 -> regs d RSI = W 0 ->
  exists after, drive outputExecute 9
    (State d (destination b (regs d RDI) (regs d RSI))) bits = Some (after,skip (skip bits)) /\
    OutputAt b 2633456 1499858 4713 d after /\
    regs (machine after) RSI = regs d RDI /\ regs (machine after) RAX = W 0.
Proof.
  intros Code Slot NotAccept Live Ok.
  pose proof (nonresource b d bits Code NotAccept Live) as First.
  assert (Take : X64Words.eqb (regs d RSI) (W 0) = true)
    by (rewrite Ok; apply X64Words.eqb_refl).
  rewrite Take in First.
  pose proof (send_Ok b (otherStart d bits) (skip bits) Code Slot) as Last.
  eexists. split; [exact (drive_more _ _ _ _ _ _ _ _ _ First Last)|].
  split; [apply output_at; reflexivity|split; reflexivity].
Qed.

Lemma tagged_entry b d bits :
  Loaded (dmem d) b -> accepted (regs d RDI) (regs d RSI) = false ->
  regs d RSI <> W 1 -> regs d RSI <> W 0 ->
  drive outputExecute 4 (State d (destination b (regs d RDI) (regs d RSI))) bits =
    Some (State (otherStart d bits) (site b 1499896),skip bits).
Proof.
  intros Code NotAccept Live Tagged.
  pose proof (nonresource b d bits Code NotAccept Live) as First.
  rewrite (proj2 (X64Words.eqb_false _ _) Tagged) in First. exact First.
Qed.

End X64OutputPaths.
Print Assumptions X64OutputPaths.accept_output X64OutputPaths.resource_output
  X64OutputPaths.ok_output X64OutputPaths.tagged_entry.
