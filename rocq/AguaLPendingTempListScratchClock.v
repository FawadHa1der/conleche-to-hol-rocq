(** A normal completion of the initial zeroing loop bounds
    the first length. Each completed iteration contributes at most
    one to its local counter and consumes one unit of interpreter
    fuel. No bound on the machine sum of the lengths is needed. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolRoom
  AguaLPendingSliceBounds AguaLPendingSliceGuards AguaLPendingSliceCount
  AguaLPendingSliceCopies AguaLPendingSliceDirect AguaCheckerSourceProgram AguaLPendingTempListScratchPosition
  AguaLAbiLayout AguaLAbiBinaryCode AguaLPendingLqPath AguaLPendingSliceTrace.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolRoom
  AguaLPendingSliceBounds AguaLPendingSliceGuards AguaLPendingSliceCount
  AguaLPendingTempListScratchPosition AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListScratchClock.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U add sub abiFuelM exec invoke set64.
Definition Budget k := Z.of_nat k <= 4611686018427387904.
Lemma budget initial owner k c s :
  site abiFuelM initial owner k c s -> Budget k.
Proof.
  unfold site. intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup].
  - unfold Budget. rewrite AguaLAbiBinaryCode.abi_fuel_binary. lia.
  - exact IH.
  - exact IH.
  - exact IH.
  - exact IH.
  - unfold Budget in *. rewrite Nat2Z.inj_succ in IH. lia.
  - unfold Budget in *. rewrite Nat2Z.inj_succ in IH. lia.
Qed.
Lemma increment x : U (add x (W 1)) <= U x + 1.
Proof.
  rewrite add_unsigned,one_unsigned. apply Z.mod_le;[pose proof (U_range x);lia|unfold wordModulus;lia].
Qed.
Definition zeroStep :=
  Seq (St64T 0 (Var 12) (Binary BAdd (Var 13) (Var 6)) (Const (W 0)))
    (Assign 6 (Binary BAdd (Var 6) (Const (W 1)))).
Definition zeroTest := Compare Ult (Var 6) (Var 1).
Definition zeroLoop := While zeroTest zeroStep.
Lemma one k s r t :
  step P (exec P k) zeroStep s = Ok (r,t) ->
  r = Normal /\ locals t 1 = locals s 1 /\ U (locals t 6) <= U (locals s 6) + 1.
Proof.
  intro Run. cbn [zeroStep step bind evalE] in Run.
  lazymatch type of Run with
  | context [if ?b then _ else _] => destruct b;cbn [step bind evalE] in Run;[|discriminate]
  end.
  injection Run as Signal Last. subst r t.
  split;[reflexivity|]. split;[reflexivity|exact (increment (locals s 6))].
Qed.
Lemma complete k s t :
  step P (exec P k) zeroLoop s = Ok (Normal,t) ->
  U (locals t 1) <= U (locals s 6) + Z.of_nat k.
Proof.
  revert s t. induction k as [|k IH];intros s t Run;
    unfold zeroLoop in Run;cbn [step] in Run;
    destruct (bind_ok Run) as [flag [Test Done]];destruct flag.
  - destruct (bind_ok Done) as [[sig u] [Body Next]].
    destruct (one _ _ _ _ Body) as [Eq _]. subst sig. cbn [bind] in Next.
    rewrite exec_zero in Next. discriminate.
  - change (Ok (Normal,s) = Ok (Normal,t)) in Done. injection Done as Eq. subst t.
    cbn [zeroTest evalC evalCmp evalE bind] in Test. injection Test as No.
    apply Z.ltb_ge in No. lia.
  - destruct (bind_ok Done) as [[sig u] [Body Next]].
    destruct (one _ _ _ _ Body) as [Eq [_ More]]. subst sig. cbn [bind] in Next.
    rewrite exec_unroll in Next. pose proof (IH u t Next).
    rewrite Nat2Z.inj_succ. lia.
  - change (Ok (Normal,s) = Ok (Normal,t)) in Done. injection Done as Eq. subst t.
    cbn [zeroTest evalC evalCmp evalE bind] in Test. injection Test as No.
    apply Z.ltb_ge in No. lia.
Qed.
Lemma filled k s t :
  Budget k -> locals s 6 = W 0 -> locals s 7 = W 0 ->
  locals s 13 = poolIndex (poolTop (heap s)) ->
  step P (exec P (Nat.pred k)) zeroLoop s = Ok (Normal,t) ->
  locals t 13 = poolIndex (poolTop (heap t)) /\
  U (locals t 1) <= 4611686018427387904 /\
  U (locals t 7) + Z.of_nat k <= 4611686018427387904.
Proof.
  intros Clock First Second Base Run.
  pose proof (complete _ _ _ Run) as Width. rewrite First,zero_unsigned in Width.
  assert (Yes : protected [13%nat;7%nat] zeroLoop = true) by reflexivity.
  destruct (scratch_frame _ _ _ _ _ Yes Run) as [Loc [_ Index]].
  rewrite Index,(Loc 13%nat (or_introl eq_refl)),
    (Loc 7%nat (or_intror (or_introl eq_refl))),Second,zero_unsigned.
  split;[exact Base|]. unfold Budget in Clock. lia.
Qed.
End AguaLPendingTempListScratchClock.
