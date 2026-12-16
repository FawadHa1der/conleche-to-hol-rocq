(** The short TEST r32,r32 used in main examines only the low dword.
    This fallback handles the self-register case. It leaves all registers
    untouched, consumes the single undefined AF bit, and preserves every
    existing successful loopExecute trace. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes
  X64DecodeRM X64NumericDecode X64ExecutionBound X64PrintGuard
  X64OutputExecution X64OutputSteps X64CallerExecution X64PLTExecution X64MainAdvance.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes
  X64DecodeRM X64NumericDecode X64ExecutionBound X64PrintGuard
  X64OutputExecution X64OutputSteps X64CallerExecution X64PLTExecution X64MainAdvance.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainTest32.

Definition decodeTest32 (xs : list byte) : option reg :=
  match xs with
  | [] => None
  | op :: args =>
    if UB op =? 133 then
      match decodeRM 0 args with
      | Some (r, Reg q, 1%nat) => if reg_eq_dec r q then Some r else None
      | _ => None
      end
    else None
  end.

Definition low d r := lo32 (U (regs d r)).
Definition tested32 d r af := setFlags d (flags32 (low d r) false af false).

Definition testExecute s :=
  match loopExecute s with
  | Invalid =>
    let p := pc s in let d := machine s in
    match decodeTest32 (currentBytes (dmem d) p 15) with
    | Some r =>
      let n := offset p 2 in
      ExecAccess p n (Undefined (fun af => Done (State (tested32 d r af) n)))
    | None => Invalid
    end
  | original => original
  end.

Lemma lift_loop_step s bits result :
  choose (loopExecute s) bits = Some result ->
  choose (testExecute s) bits = Some result.
Proof.
  unfold testExecute. destruct (loopExecute s); try discriminate; exact (fun H => H).
Qed.

Theorem lift_loop n : forall s bits result,
  drive loopExecute n s bits = Some result ->
  drive testExecute n s bits = Some result.
Proof.
  induction n as [|n IH]; intros s bits result Run; [exact Run|].
  cbn [drive] in Run |- *.
  destruct (choose (loopExecute s) bits) as [[next rest]|] eqn:Choice; [|discriminate].
  rewrite (lift_loop_step _ _ _ Choice). exact (IH _ _ _ Run).
Qed.

Lemma lift_basic n s bits result :
  drive outputExecute n s bits = Some result ->
  drive testExecute n s bits = Some result.
Proof. intro Run. apply lift_loop, lift_original. exact Run. Qed.

Lemma single b a k d bits next rest :
  Step b a d bits k next rest ->
  drive testExecute 1 (State d (site b a)) bits =
    Some (State next (site b k),rest).
Proof.
  intro Run. apply lift_basic. exact (link _ _ _ _ _ _ _ 0 _ _ Run eq_refl).
Qed.

(** A TEST with no REX prefix misses every previous decoder. *)
Lemma test32_step b a k d bits modrm r :
  a + 2 = k ->
  (forall suffix, decodeTest32 (B 133 :: modrm :: suffix) = Some r) ->
  BytesAt (dmem d) (site b a) [B 133; modrm] ->
  drive testExecute 1 (State d (site b a)) bits =
    Some (State (tested32 d r (bits 0%nat)) (site b k),skip bits).
Proof.
  intros Next Decode Code.
  destruct (current_prefix 15 _ _ _ Code ltac:(cbn [List.length]; lia)) as [suffix Window].
  change (currentBytes (dmem d) (site b a) 15 = B 133 :: modrm :: suffix) in Window.
  assert (Miss : loopExecute (State d (site b a)) = Invalid).
  { unfold loopExecute, pltExecute, callerExecute, outputExecute.
    cbn [machine pc]. rewrite Window. reflexivity. }
  cbn [drive]. unfold testExecute. rewrite Miss. cbn [machine pc].
  rewrite Window, Decode, (advance b a 2 k Next). reflexivity.
Qed.

Lemma tested_ne d r af :
  test CNE (status (tested32 d r af)) = negb (low d r =? 0).
Proof. reflexivity. Qed.

End X64MainTest32.
Print Assumptions X64MainTest32.lift_loop X64MainTest32.test32_step.
