(** Narrow DEC in the option-handling code. This form differs from the
    64-bit DEC in the advice loop. EBP is zero extended, CF survives and
    all other arithmetic flags are those of the low dword minus one. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Memory X64SetupStoreBytes X64DecodeRM
  X64DecodeChecker X64NumericDecode X64NumericExecution X64ExecutionBound X64PrintGuard
  X64OutputExecution X64OutputSteps X64CallerExecution X64PLTExecution X64MainAdvance
  X64MainTest32.
Import ListNotations X64Words X64 X64Memory X64SetupStoreBytes X64DecodeRM
  X64DecodeChecker X64NumericDecode X64NumericExecution X64ExecutionBound X64PrintGuard
  X64OutputExecution X64OutputSteps X64CallerExecution X64PLTExecution X64MainAdvance
  X64MainTest32.
Open Scope Z_scope.
Open Scope list_scope.
Unset Implicit Arguments.
Module X64MainDec32.

Definition decodeDec32 (xs : list byte) : option reg :=
  match xs with
  | op :: args =>
    if UB op =? 255 then
      match decodeRM 0 args with
      | Some (RCX, Reg r, 1%nat) => Some r
      | _ => None
      end
    else None
  | [] => None
  end.

Definition dec32 d r :=
  let x := low d r in let f := cmpFlags32 x 1 in
  let flags' := Flags (cf (status d)) (pf f) (af f) (zf f) (sf f) (ofl f) in
  setReg (setFlags d flags') r (W (lo32 (x-1))).

Definition argvExecute s :=
  match testExecute s with
  | Invalid =>
    let p := pc s in let d := machine s in
    match decodeDec32 (currentBytes (dmem d) p 15) with
    | Some r => let n := offset p 2 in ExecAccess p n (Done (State (dec32 d r) n))
    | None => Invalid
    end
  | original => original
  end.

Lemma lift_test_step s bits result :
  choose (testExecute s) bits = Some result ->
  choose (argvExecute s) bits = Some result.
Proof.
  unfold argvExecute. destruct (testExecute s); try discriminate; exact (fun H => H).
Qed.

Theorem lift_test n : forall s bits result,
  drive testExecute n s bits = Some result ->
  drive argvExecute n s bits = Some result.
Proof.
  induction n as [|n IH]; intros s bits result Run; [exact Run|].
  cbn [drive] in Run |- *.
  destruct (choose (testExecute s) bits) as [[next rest]|] eqn:Choice; [|discriminate].
  rewrite (lift_test_step _ _ _ Choice). exact (IH _ _ _ Run).
Qed.

Lemma lift_scalar n s bits result :
  drive outputExecute n s bits = Some result ->
  drive argvExecute n s bits = Some result.
Proof. intro Run. apply lift_test, lift_basic. exact Run. Qed.

Lemma dec_ebp b a k d bits :
  a+2 = k -> BytesAt (dmem d) (site b a) [B 255; B 205] ->
  drive argvExecute 1 (State d (site b a)) bits =
    Some (State (dec32 d RBP) (site b k),bits).
Proof.
  intros Next Code.
  destruct (current_prefix 15 _ _ _ Code ltac:(cbn [List.length]; lia)) as [suffix Window].
  change (currentBytes (dmem d) (site b a) 15 = B 255 :: B 205 :: suffix) in Window.
  assert (Miss : testExecute (State d (site b a)) = Invalid).
  { unfold testExecute, loopExecute, pltExecute, callerExecute, outputExecute.
    cbn [machine pc]. rewrite Window. reflexivity. }
  assert (Decode : decodeDec32 (B 255 :: B 205 :: suffix) = Some RBP) by reflexivity.
  cbn [drive]. unfold argvExecute. rewrite Miss. cbn [machine pc].
  rewrite Window, Decode, (advance b a 2 k Next). reflexivity.
Qed.

(** Near Jcc, with a signed displacement in the following four bytes. *)
Lemma near_step b a k target delta d bits cc disp c :
  (List.length disp = 4)%nat -> a+6 = k -> k+delta = target ->
  decodeCondition (UB cc - 128) = Some c -> signedLE 4 disp = Some delta ->
  BytesAt (dmem d) (site b a) (B 15 :: cc :: disp) ->
  Step b a d bits (if test c (status d) then target else k) d bits.
Proof.
  intros Width Sum Dest Cond Read Code.
  destruct (current_prefix 15 _ _ _ Code ltac:(cbn [List.length]; lia)) as [suffix Window].
  pose proof (proj2 (signedLE_prefix _ _ suffix _ Read)) as Signed.
  pose proof (advance b a 6 k Sum) as Next.
  assert (Target : numericTarget (site b a) ((B 15 :: cc :: disp) ++ suffix) = site b target).
  { change (displacementTarget (site b a) 6 4 (disp ++ suffix) = site b target).
    unfold displacementTarget. rewrite Signed, Next. exact (relocate _ _ _ _ Dest). }
  assert (Decode : numericDecode (site b a) ((B 15 :: cc :: disp) ++ suffix) =
    Some (JumpIf c EmptyString,6%nat)).
  { change (relativeCond (fun _ => numericTarget (site b a) ((B 15 :: cc :: disp) ++ suffix))
      EmptyString (site b a) (UB cc - 128) 6 4 (disp ++ suffix) =
      Some (JumpIf c EmptyString,6%nat)).
    unfold relativeCond. rewrite Cond. unfold relative.
    rewrite Signed, Target, Next, (relocate _ _ _ _ Dest), X64Words.eqb_refl. reflexivity. }
  unfold Step. apply lift_step. unfold numericExecute. cbn [machine pc].
  rewrite Window, Decode, Target, Next. cbn [interp].
  destruct (test c (status d)); reflexivity.
Qed.

Local Opaque W U.

Lemma low_range d r : 0 <= low d r < 4294967296.
Proof. unfold low, lo32. apply Z.mod_pos_bound. lia. Qed.

Lemma low_word x : 0 <= x < 4294967296 -> lo32 (U (W x)) = x.
Proof.
  intro Range. unfold lo32. rewrite U_W.
  rewrite (Z.mod_small x wordModulus) by (unfold wordModulus; lia).
  now apply Z.mod_small.
Qed.

Lemma dec_ebp_result d : 1 <= low d RBP ->
  low (dec32 d RBP) RBP = low d RBP - 1 /\
  cf (status (dec32 d RBP)) = cf (status d).
Proof.
  intro Bound. split; [|reflexivity].
  pose proof (low_range d RBP).
  change (lo32 (U (W (lo32 (low d RBP-1)))) = low d RBP-1).
  replace (lo32 (low d RBP-1)) with (low d RBP-1)
    by (symmetry; unfold lo32; apply Z.mod_small; lia).
  apply low_word. lia.
Qed.

Lemma test_sign d r af :
  test CS (status (tested32 d r af)) = (sign32 (low d r) <? 0).
Proof. exact (sign_flag32 _ (low_range d r)). Qed.

Lemma test_nonpositive d r af :
  test CLE (status (tested32 d r af)) = (sign32 (low d r) <=? 0).
Proof.
  change (xorb (Z.testbit (low d r) 31) false || (low d r =? 0) =
    (sign32 (low d r) <=? 0)).
  pose proof (low_range d r) as Bound. rewrite (sign_flag32 _ Bound).
  assert (X : forall v, xorb v false = v) by (intros []; reflexivity).
  apply Bool.eq_true_iff_eq. rewrite X, Bool.orb_true_iff,
    Z.ltb_lt, Z.eqb_eq, Z.leb_le.
  unfold sign32. destruct (low d r <? 2147483648) eqn:High;
    [apply Z.ltb_lt in High|apply Z.ltb_ge in High]; lia.
Qed.

End X64MainDec32.
Print Assumptions X64MainDec32.lift_test X64MainDec32.dec_ebp_result X64MainDec32.test_nonpositive.
