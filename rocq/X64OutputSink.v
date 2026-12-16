(** One call to a byte stream that accepts at most capacity additional
    octets. On a short write, the prefix remains visible and the return
    is -1. A successful puts chooses the byte count as its nonnegative
    return. No write, flush or buffering policy of libc is assumed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64SetupStoreBytes
  X64OutputSteps X64OutputBytes X64OutputReturn X64MainReturnFrame X64OutputService
  X64OutputServiceRet X64OutputFormat.
Import ListNotations X64Words X64 X64ExecutionBound X64SetupStoreBytes
  X64OutputSteps X64OutputBytes X64OutputReturn X64MainReturnFrame X64OutputService
  X64OutputServiceRet X64OutputFormat.
Open Scope list_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64OutputSink.

Definition reported (capacity : nat) (xs : list Z) : Z :=
  if (List.length xs <=? capacity)%nat then Z.of_nat (List.length xs) else -1.

Definition stopAt called capacity xs :=
  State (setReg (machine called) RAX (W (reported capacity xs)))
    (site 4194304 1499878).

Definition serve value capacity (stream : list Z) called :=
  match formatted value called with
  | None => None
  | Some xs => Some (stream ++ firstn capacity xs, stopAt called capacity xs)
  end.

Local Opaque W U formatted site.
Lemma complete_count cap xs :
  (List.length xs <= cap)%nat -> reported cap xs = Z.of_nat (List.length xs).
Proof. intro Fit. unfold reported. now rewrite (proj2 (Nat.leb_le _ _) Fit). Qed.

Lemma short_count cap xs :
  (cap < List.length xs)%nat -> reported cap xs = -1.
Proof. intro Cut. unfold reported. now rewrite (proj2 (Nat.leb_gt _ _) Cut). Qed.

Lemma as_signed cap xs :
  (List.length xs <= 212)%nat ->
  X64Words.S (W (reported cap xs)) = reported cap xs.
Proof.
  intro Bound. unfold X64Words.S. rewrite U_W. unfold reported.
  destruct (List.length xs <=? cap)%nat.
  - unfold halfModulus,wordModulus. rewrite Z.mod_small by lia.
    rewrite (proj2 (Z.ltb_lt (Z.of_nat (List.length xs)) 9223372036854775808) ltac:(lia)).
    reflexivity.
  - reflexivity.
Qed.

Lemma preserved called cap xs :
  BytesAt (dmem (machine called)) (site 4194304 1499878) returnAccept ->
  BeforeRet called (stopAt called cap xs).
Proof.
  intro Opcode. split; [exact Opcode|].
  split; [reflexivity|]. split; intros; reflexivity.
Qed.

(** Determine the actual post-RET data from the one-step decoder.
    Independent of the final print status and the caller's target. *)
Theorem popped called cap xs resumed :
  HasReturn called -> BeforeRet called (stopAt called cap xs) ->
  OneRet (stopAt called cap xs) resumed ->
  machine resumed =
    retData (setReg (machine called) RAX (W (reported cap xs))).
Proof.
  intros [target Read] [Code _] Given.
  pose proof (execute_ret (setReg (machine called) RAX (W (reported cap xs)))
    (site 4194304 1499878) target Code Read) as Step.
  specialize (Given (fun _ => false)). specialize (Step (fun _ => false)).
  unfold stopAt in Given. rewrite Step in Given.
  exact (f_equal (fun r : option (state * Bits) =>
    match r with Some (s,_) => machine s | None => machine called end) (eq_sym Given)).
Qed.

Theorem execute (value : Z -> word) called cap stream xs :
  value 2642560 <> value 2642472 ->
  BytesAt (dmem (machine called)) (site 4194304 1499878) returnAccept ->
  Invocation value called xs -> (List.length xs <= 212)%nat ->
  serve value cap stream called = Some (stream ++ firstn cap xs,stopAt called cap xs) /\
  BeforeRet called (stopAt called cap xs).
Proof.
  intros Distinct Code Call Fit. split.
  - unfold serve. now rewrite (exact_bytes _ _ _ Distinct Call Fit).
  - exact (preserved _ _ _ Code).
Qed.

End X64OutputSink.
Print Assumptions X64OutputSink.as_signed X64OutputSink.popped X64OutputSink.execute.
