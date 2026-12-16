(** The caller uses REX.B to address the high register in a 32-bit
    group-1 comparison. Preserve every successful outputExecute trace.
    The fallback reuses the ordinary ModR/M decoder and Cmp32 flags. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes
  X64NumericDecode X64NumericExecution X64ExecutionBound X64DecodeRM
  X64OutputExecution X64OutputSteps.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes
  X64NumericDecode X64NumericExecution X64ExecutionBound X64DecodeRM
  X64OutputExecution X64OutputSteps.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64CallerExecution.

Definition decodeCompare (xs : list byte) : option (extra * nat) :=
  match xs with
  | prefix :: op :: args =>
    if (UB prefix =? 65) && (UB op =? 131) then
      match decodeRM 65 args, signedLE 1 (skipn 1 args) with
      | Some (RDI,Reg r,_), Some z => Some (Cmp32 r z,4%nat)
      | _,_ => None
      end
    else None
  | _ => None
  end.

Definition callerExecute s :=
  match outputExecute s with
  | Invalid =>
    let p := pc s in let d := machine s in
    match decodeCompare (currentBytes (dmem d) p 15) with
    | Some (op,width) => let n := offset p width in ExecAccess p n (runExtra d n op)
    | None => Invalid
    end
  | original => original
  end.

Lemma lift_output_step s bits result :
  choose (outputExecute s) bits = Some result ->
  choose (callerExecute s) bits = Some result.
Proof.
  unfold callerExecute. destruct (outputExecute s); try discriminate; exact (fun H => H).
Qed.

Theorem lift_output n : forall s bits result,
  drive outputExecute n s bits = Some result ->
  drive callerExecute n s bits = Some result.
Proof.
  induction n as [|n IH]; intros s bits result Run; [exact Run|].
  cbn [drive] in Run |- *.
  destruct (choose (outputExecute s) bits) as [[next rest]|] eqn:Choice; [|discriminate].
  rewrite (lift_output_step _ _ _ Choice). exact (IH _ _ _ Run).
Qed.

(** Signed JL tests the low 32 bits only. Prove the branch predicate
    even for negative values and subtraction overflow. *)
Definition jobs mode := sign32 (lo32 (U mode)).
Definition sequential mode := jobs mode <? 2.

Lemma sign_range32 x :
  0 <= x < 4294967296 -> -2147483648 <= sign32 x < 2147483648.
Proof.
  intro Range. unfold sign32. destruct (x <? 2147483648) eqn:High;
    [apply Z.ltb_lt in High|apply Z.ltb_ge in High]; lia.
Qed.

Lemma sign_flag32 x :
  0 <= x < 4294967296 -> Z.testbit x 31 = (sign32 x <? 0).
Proof.
  intro Range. rewrite Z.testbit_eqb by lia.
  change (((x / 2147483648) mod 2 =? 1) = (sign32 x <? 0)).
  unfold sign32. destruct (x <? 2147483648) eqn:High.
  - apply Z.ltb_lt in High. rewrite Z.div_small by lia.
    change (false = (x <? 0)). symmetry. apply Z.ltb_ge. lia.
  - apply Z.ltb_ge in High.
    assert (D : x / 2147483648 = 1).
    { symmetry. apply (Z.div_unique x 2147483648 1 (x-2147483648)).
      - left. lia.
      - ring. }
    rewrite D. change (true = (x-4294967296 <? 0)). symmetry. apply Z.ltb_lt. lia.
Qed.

Lemma signed_cmp_two x :
  0 <= x < 4294967296 -> test CL (cmpFlags32 x 2) = (sign32 x <? 2).
Proof.
  intro Range. set (v := lo32 (x-2)).
  assert (Result : 0 <= v < 4294967296).
  { unfold v, lo32. apply Z.mod_pos_bound. lia. }
  assert (Congruent : exists k, sign32 v = sign32 x - 2 + 4294967296*k).
  { pose proof (Z.div_mod (x-2) 4294967296 ltac:(lia)) as Eq.
    change (x-2 = 4294967296*((x-2)/4294967296) + v) in Eq.
    unfold sign32. destruct (v <? 2147483648), (x <? 2147483648).
    - exists (-((x-2)/4294967296)). lia.
    - exists (1-((x-2)/4294967296)). lia.
    - exists (-1-((x-2)/4294967296)). lia.
    - exists (-((x-2)/4294967296)). lia. }
  change (xorb (Z.testbit v 31) (negb (sign32 v =? sign32 x - 2)) =
    (sign32 x <? 2)).
  rewrite (sign_flag32 _ Result).
  destruct Congruent as [k Eq]. pose proof (sign_range32 _ Result) as A.
  pose proof (sign_range32 _ Range) as B.
  destruct (sign32 v <? 0) eqn:Sign;
  destruct (sign32 v =? sign32 x - 2) eqn:Overflow;
  destruct (sign32 x <? 2) eqn:Less; try reflexivity;
    try apply Z.ltb_lt in Sign; try apply Z.ltb_ge in Sign;
    try apply Z.eqb_eq in Overflow; try apply Z.eqb_neq in Overflow;
    try apply Z.ltb_lt in Less; try apply Z.ltb_ge in Less; exfalso; lia.
Qed.

Lemma signed_mode mode :
  test CL (cmpFlags32 (lo32 (U mode)) (lo32 2)) = sequential mode.
Proof. apply signed_cmp_two. unfold lo32. apply Z.mod_pos_bound. lia. Qed.

End X64CallerExecution.
Print Assumptions X64CallerExecution.lift_output X64CallerExecution.signed_mode.
