(** name_rec_i has already allocated its output slice when
    it stores digits. Prove the decimal character bound from the
    actual multiply-high constant and shifted quotient. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat
  ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolRoom
  AguaLPendingSliceBounds AguaLPendingSliceGuards AguaLPendingSliceCount
  AguaLPendingSliceCopies AguaLPendingSliceDirect AguaCheckerSourceProgram
  AguaLBceArithmetic AguaLPendingTempHandles AguaLPendingTempListAfterName
  AguaLPendingTempListAfterWrites AguaCheckerSourcePart032
  AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff.
Import ListNotations X64Words X64CompilerBin AguaL AguaLBceLoads
  AguaLArenaPool AguaLArenaPoolAddress AguaLArenaSlots AguaLFrontPoolRoom
  AguaLPendingSliceBounds AguaLPendingSliceGuards AguaLPendingSliceCount AguaLPendingTempHandles AguaLAbiLayout AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListScratchDigits.
Local Notation P := AguaCheckerSourceProgram.
Definition reciprocal := W 14757395258967641293.
Definition tenth w := evalBin BShr (evalBin BMulHi w reciprocal) (W 3).
Definition digit w := add (W 48) (sub w (mul (tenth w) (W 10))).
Lemma reciprocal_value : U reciprocal = 14757395258967641293.
Proof. reflexivity. Qed.
Lemma shift_amount : U (W 3) mod 64 = 3.
Proof. reflexivity. Qed.
Lemma ascii : U (W 48) = 48 /\ U (W 10) = 10.
Proof. split;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U add sub mul exec invoke set64.
Lemma divide_ten w : 0 <= U w - U (tenth w) * 10 < 10.
Proof.
  unfold tenth. rewrite AguaLBceArithmetic.shr_unsigned,shift_amount.
  rewrite Z.shiftr_div_pow2 by lia.
  change (0 <= U w - (U (W ((U w * U reciprocal) / wordModulus)) / 8) * 10 < 10).
  rewrite U_W,reciprocal_value.
  pose proof (U_range w) as Width.
  set (p := U w * 14757395258967641293).
  pose proof (Z.div_mod p wordModulus ltac:(unfold wordModulus;lia)) as H.
  pose proof (Z.mod_pos_bound p wordModulus ltac:(unfold wordModulus;lia)) as R.
  pose proof (Z.div_mod (p / wordModulus) 8 ltac:(lia)) as K.
  pose proof (Z.mod_pos_bound (p / wordModulus) 8 ltac:(lia)) as L.
  assert (Fit : 0 <= p / wordModulus < wordModulus).
  { unfold p,wordModulus in *. lia. }
  rewrite Z.mod_small by exact Fit. unfold p,wordModulus in *. lia.
Qed.
Lemma digit_range w : Low (digit w).
Proof.
  pose proof (divide_ten w). pose proof (U_range w). pose proof (U_range (tenth w)).
  unfold digit,Low. rewrite add_unsigned,sub_unsigned,mul_unsigned,(proj1 ascii),(proj2 ascii).
  rewrite (Z.mod_small (U (tenth w) * 10)) by lia.
  rewrite (Z.mod_small (U w - U (tenth w) * 10)) by (unfold wordModulus;lia).
  rewrite Z.mod_small by (unfold wordModulus;lia). lia.
Qed.
Fixpoint Width k c s {struct c} : Prop := match c with
  | Seq a b => Width k a s /\ forall t,
      step P (exec P (Nat.pred k)) a s = Ok (Normal,t) -> Width k b t
  | Ite _ a b => Width k a s /\ Width k b s
  | While _ a => forall j t, Width j a t
  | St64T _ _ _ e => AguaLPendingTempListAfterWrites.constant e = false ->
      forall x, evalE e s = Ok x -> Low x
  | _ => True
  end.
Lemma entry k s : Width k (body AguaCheckerSourceFn1050) s.
Proof.
  cbn [body AguaCheckerSourceFn1050].
  do 4 (split;[exact I|];intros ? _).
  do 4 (split;[intro H;vm_compute in H;discriminate H|];intros ? _).
  do 2 (split;[exact I|];intros ? _).
  split.
  - intros n u. split;[exact I|]. intros a _.
    split;[exact I|]. intros b Run. cbn [step evalE bind] in Run.
    injection Run as Eq. subst b. split;[|intros;exact I]. intros _ x Eval.
    change (Ok (digit (locals a 5)) = Ok x) in Eval.
    injection Eval as Same. subst x. apply digit_range.
  - split;[exact I|]. intros digitsState _. split;[split;exact I|intros;exact I].
Qed.
Lemma reached fuel initial owner k c s :
  site fuel initial owner k c s -> owner = "name_rec_i" -> Width k c s.
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH Prefix
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test Prefix
    |owner k outputs name args s values fd Parent IH Args Lookup];intro Pick.
  - discriminate Pick.
  - exact (proj1 (IH Pick)).
  - exact (proj2 (IH Pick) mid Prefix).
  - destruct b;[exact (proj1 (IH Pick))|exact (proj2 (IH Pick))].
  - exact (IH Pick _ _).
  - exact (IH Pick).
  - subst name. rewrite AguaLPendingTempListAfterName.code in Lookup.
    injection Lookup as Eq. subst fd. apply entry.
Qed.
Theorem narrow fuel initial k a tier j e s v :
  site fuel initial "name_rec_i" k (St64T a tier j e) s ->
  AguaLPendingTempListAfterWrites.constant e = false -> evalE e s = Ok v -> Low v.
Proof. intros Path Active. exact (reached _ _ _ _ _ _ Path eq_refl Active v). Qed.
End AguaLPendingTempListScratchDigits.
