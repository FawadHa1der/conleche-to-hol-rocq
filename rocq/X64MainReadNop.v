(** Extend the current-memory evaluator for the 14-byte NOP immediately
    before read. Match the actual legacy prefix sequence, escape opcode
    and /0 ModRM form. Decode the SIB and four-byte displacement. NOP
    executes without accessing the syntactic memory operand. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes
  X64DecodeRM X64ExecutionBound X64OutputExecution X64OutputSteps X64CallerExecution
  X64PLTExecution X64MainAdvance X64MainTest32 X64MainDec32 X64MainMapDecode
  X64MainCloseDecode.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes X64DecodeRM
  X64ExecutionBound X64OutputExecution X64OutputSteps X64CallerExecution
  X64PLTExecution X64MainAdvance X64MainTest32 X64MainDec32 X64MainMapDecode
  X64MainCloseDecode.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainReadNop.

Definition padding := [B 102; B 102; B 102; B 102; B 102; B 46; B 15; B 31; B 132; B 0; B 0; B 0; B 0; B 0].

Definition padding14 (xs : list byte) :=
  match xs with
  | a :: b :: c :: d :: e :: cs :: esc :: op :: tail =>
    (UB a =? 102) && (UB b =? 102) && (UB c =? 102) && (UB d =? 102) &&
    (UB e =? 102) && (UB cs =? 46) && (UB esc =? 15) && (UB op =? 31) &&
    match decodeRM 0 tail with
    | Some (RAX,Mem _,6%nat) => true
    | _ => false
    end
  | _ => false
  end.

Definition readExecute s :=
  match closeExecute s with
  | Invalid =>
    let p := pc s in let d := machine s in
    if padding14 (currentBytes (dmem d) p 15)
    then let n := offset p 14 in ExecAccess p n (Done (State d n))
    else Invalid
  | original => original
  end.

Lemma lift_close_step s bits result :
  choose (closeExecute s) bits = Some result ->
  choose (readExecute s) bits = Some result.
Proof.
  unfold readExecute. destruct (closeExecute s); try discriminate; exact (fun H => H).
Qed.

Theorem lift_close n : forall s bits result,
  drive closeExecute n s bits = Some result ->
  drive readExecute n s bits = Some result.
Proof.
  induction n as [|n IH]; intros s bits result Run; [exact Run|].
  cbn [drive] in Run |- *.
  destruct (choose (closeExecute s) bits) as [[next rest]|] eqn:Choice; [|discriminate].
  rewrite (lift_close_step _ _ _ Choice). exact (IH _ _ _ Run).
Qed.

Theorem nop_step b d bits :
  BytesAt (dmem d) (site b 1498578) padding ->
  drive readExecute 1 (State d (site b 1498578)) bits =
    Some (State d (site b 1498592),bits).
Proof.
  intro Code.
  destruct (current_prefix 15 _ _ _ Code ltac:(cbn [padding List.length]; lia))
    as [suffix Window].
  assert (Old : closeExecute (State d (site b 1498578)) = Invalid).
  { unfold closeExecute, mapExecute, argvExecute, testExecute, loopExecute,
      pltExecute, callerExecute, outputExecute.
    cbn [machine pc]. rewrite Window. reflexivity. }
  assert (Nop : padding14 (padding ++ suffix) = true) by reflexivity.
  cbn [drive]. unfold readExecute. rewrite Old. cbn [machine pc].
  rewrite Window, Nop, (advance b 1498578 14 1498592 eq_refl). reflexivity.
Qed.

End X64MainReadNop.
Print Assumptions X64MainReadNop.lift_close X64MainReadNop.nop_step.
