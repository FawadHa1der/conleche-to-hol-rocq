(** FF /4 with mod=00 r/m=101 in 64-bit mode. The signed displacement
    is relative to the next instruction. This instruction reads an
    eight-byte pointer and leaves every register and flag unchanged. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes
  X64NumericDecode X64NumericExecution X64ExecutionBound X64DecodeRM
  X64OutputExecution X64OutputSteps X64MainMoves X64CallerExecution X64PLTImage.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes
  X64NumericDecode X64NumericExecution X64ExecutionBound X64DecodeRM
  X64OutputExecution X64OutputSteps X64MainMoves X64CallerExecution X64PLTImage.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64PLTExecution.

Definition indirect (xs : list byte) :=
  match xs with
  | op :: modrm :: delta =>
    if (UB op =? 255) && (UB modrm =? 37) then signedLE 4 delta else None
  | _ => None
  end.

Definition pltExecute s :=
  match callerExecute s with
  | Invalid =>
    let p := pc s in let d := machine s in
    match indirect (currentBytes (dmem d) p 15) with
    | Some disp =>
      let n := offset p 6 in
      ExecAccess p n (readMem 8 d (add n (W disp)) (fun target e => Done (State e target)))
    | None => Invalid
    end
  | original => original
  end.

Lemma lift_caller_step s bits result :
  choose (callerExecute s) bits = Some result ->
  choose (pltExecute s) bits = Some result.
Proof.
  unfold pltExecute. destruct (callerExecute s); try discriminate; exact (fun H => H).
Qed.

Theorem lift_caller n : forall s bits result,
  drive callerExecute n s bits = Some result ->
  drive pltExecute n s bits = Some result.
Proof.
  induction n as [|n IH]; intros s bits result Run; [exact Run|].
  cbn [drive] in Run |- *.
  destruct (choose (callerExecute s) bits) as [[next rest]|] eqn:Choice; [|discriminate].
  rewrite (lift_caller_step _ _ _ Choice). exact (IH _ _ _ Run).
Qed.

Lemma indirect_step b d bits a slot delta disp target :
  (List.length disp = 4)%nat -> signedLE 4 disp = Some delta ->
  a + 6 + delta = slot ->
  BytesAt (dmem d) (site b a) (B 255 :: B 37 :: disp) ->
  load 8 (dmem d) (site b slot) = Some (U target) ->
  choose (pltExecute (State d (site b a))) bits = Some (State d target,bits).
Proof.
  intros Length Read Sum Code Pointer.
  destruct (current_prefix 15 _ _ _ Code ltac:(cbn [List.length]; lia)) as [suffix Window].
  pose proof (proj2 (signedLE_prefix _ _ suffix _ Read)) as Signed.
  set (xs := (B 255 :: B 37 :: disp) ++ suffix).
  assert (Old : numericDecode (site b a) xs = None) by reflexivity.
  assert (Extra : decodeExtra xs = None) by reflexivity.
  assert (Cmp : decodeCompare xs = None) by reflexivity.
  assert (Decode : indirect xs = Some delta) by exact Signed.
  assert (Unsupported : callerExecute (State d (site b a)) = Invalid).
  { unfold callerExecute,outputExecute. cbn [machine pc].
    rewrite Window. fold xs. rewrite Old,Extra. cbn [machine pc].
    try rewrite Window. try fold xs. now rewrite Cmp. }
  unfold pltExecute. rewrite Unsupported. cbn [machine pc]. rewrite Window. fold xs.
  rewrite Decode, (advance b a 6 (a+6) eq_refl), (relocate b (a+6) delta slot Sum).
  unfold readMem. rewrite Pointer,W_U. reflexivity.
Qed.

Theorem printf_step b value d bits :
  PLTLoaded b value (dmem d) ->
  choose (pltExecute (State d (site b 2633456))) bits =
    Some (State d (value 2642472),bits).
Proof.
  intros [Code [_ [Pointer _]]].
  exact (indirect_step b d bits 2633456 2642472 9010 [B 50; B 35; B 0; B 0]
    (value 2642472) eq_refl eq_refl eq_refl Code Pointer).
Qed.

Theorem puts_step b value d bits :
  PLTLoaded b value (dmem d) ->
  choose (pltExecute (State d (site b 2633632))) bits =
    Some (State d (value 2642560),bits).
Proof.
  intros [_ [Code [_ Pointer]]].
  exact (indirect_step b d bits 2633632 2642560 8922 [B 218; B 34; B 0; B 0]
    (value 2642560) eq_refl eq_refl eq_refl Code Pointer).
Qed.

End X64PLTExecution.
Print Assumptions X64PLTExecution.lift_caller X64PLTExecution.printf_step X64PLTExecution.puts_step.
