(** Connect the narrow flag calculations to the regular file mask and
    positive signed length. The byte writes preserve bits 8..63. *)
From Stdlib Require Import NArith.NArith ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64ExecutionBound X64PrintGuard X64OutputExecution
  X64MainTest32 X64MainDec32 X64MainMapDecode AguaLCompilerCmp.
Import X64Words X64 X64ExecutionBound X64PrintGuard X64OutputExecution
  X64MainTest32 X64MainDec32 X64MainMapDecode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module X64MainMapFlags.

Definition regular mode := Z.land 61440 mode =? 32768.
Definition eligible mode size := regular mode && (0 <? X64Words.S size).

Definition maskReady d := setReg d RAX (W 61440).
Definition modeMasked d mode af := andMemory (maskReady d) RAX (W mode) af.
Definition modeChecked d mode af := cmpAccumulator (modeMasked d mode af) 32768.
Definition modeResult d mode af := setCondition (modeChecked d mode af) CE RAX.
Definition sizeFlags d af := setFlags d (fromResult (regs d R14) false af false).
Definition sizeResult d af := setCondition (sizeFlags d af) CG RCX.
Definition combined d af := andBytes d RCX RAX af.
Definition decision d af := cmpLow (combined d af) RCX 1.

Local Opaque W U.

Lemma put_low d r x : loByte (putLow d r x) r = x mod 256.
Proof.
  unfold loByte, putLow. cbn [regs setReg]. rewrite putReg_same, U_W.
  rewrite Z.mod_mod_divide by (exists 72057594037927936; reflexivity).
  rewrite Z.mod_add by lia. apply Z.mod_mod. lia.
Qed.

Lemma set_low d c r : loByte (setCondition d c r) r = Z.b2z (test c (status d)).
Proof.
  unfold setCondition. rewrite put_low. destruct (test c (status d)); reflexivity.
Qed.

Lemma mask_bound mode : 0 <= mode < 4294967296 -> 0 <= Z.land 61440 mode < 4294967296.
Proof.
  intro Range. split; [apply Z.land_nonneg; left; lia|].
  pose proof (proj1 (N2Z.inj_le _ _) (N.land_le_l 61440 (Z.to_N mode))) as Bound.
  rewrite N2Z.inj_land, Z2N.id in Bound by lia.
  change (Z.land 61440 mode <= 61440) in Bound. lia.
Qed.

Lemma mode_flag d mode af :
  0 <= mode < 4294967296 -> loByte (modeResult d mode af) RAX = Z.b2z (regular mode).
Proof.
  intro Range.
  assert (Low : low (modeMasked d mode af) RAX = Z.land 61440 mode).
  { change (lo32 (U (W (Z.land (low (maskReady d) RAX) (lo32 (U (W mode)))))) =
      Z.land 61440 mode).
    assert (Mask : low (maskReady d) RAX = 61440)
      by exact (low_word 61440 ltac:(lia)).
    rewrite Mask, (low_word mode Range). apply low_word. exact (mask_bound mode Range). }
  unfold modeResult. rewrite set_low.
  change (Z.b2z (lo32 (low (modeMasked d mode af) RAX - 32768) =? 0) =
    Z.b2z (Z.land 61440 mode =? 32768)).
  rewrite Low. apply (f_equal Z.b2z). apply Bool.eq_true_iff_eq. rewrite !Z.eqb_eq.
  unfold lo32. pose proof (mask_bound mode Range). split.
  - intro Eq. apply Z.mod_divide in Eq; [|lia]. destruct Eq as [k Eq]. lia.
  - intro Eq. rewrite Eq. reflexivity.
Qed.

Lemma positive_test v af :
  test CG (fromResult v false af false) = (0 <? X64Words.S v).
Proof.
  change (negb (U v =? 0) && Bool.eqb (msb v) false = (0 <? X64Words.S v)).
  rewrite AguaLCompilerCmp.msb_signed.
  assert (Not : forall b, Bool.eqb b false = negb b) by (intros []; reflexivity).
  rewrite Not. apply Bool.eq_true_iff_eq.
  rewrite Bool.andb_true_iff, !Bool.negb_true_iff, Z.eqb_neq, Z.ltb_ge, Z.ltb_lt.
  pose proof (U_range v) as Range. unfold X64Words.S.
  destruct (U v <? halfModulus) eqn:Top;
    [apply Z.ltb_lt in Top|apply Z.ltb_ge in Top];
    unfold halfModulus, wordModulus in *; lia.
Qed.

Lemma size_flag d af :
  loByte (sizeResult d af) RCX = Z.b2z (0 <? X64Words.S (regs d R14)).
Proof. unfold sizeResult. rewrite set_low. apply (f_equal Z.b2z). apply positive_test. Qed.

Lemma combined_flag d af a c :
  loByte d RAX = Z.b2z a -> loByte d RCX = Z.b2z c ->
  test CNE (status (decision d af)) = negb (a && c).
Proof.
  intros Al Cl.
  change (negb ((loByte (combined d af) RCX - 1) mod 256 =? 0) = negb (a && c)).
  unfold combined, andBytes. rewrite put_low, Cl, Al. destruct a,c; reflexivity.
Qed.

Definition marked d mode size af1 af2 :=
  sizeResult (setReg (modeResult d mode af1) R14 size) af2.

Theorem classified d mode size af1 af2 af3 : 0 <= mode < 4294967296 ->
  test CNE (status (decision (marked d mode size af1 af2) af3)) =
    negb (eligible mode size).
Proof.
  intro Range. unfold eligible. apply combined_flag.
  - unfold marked, sizeResult, setCondition, putLow, sizeFlags, loByte.
    cbn [regs setReg setFlags].
    rewrite (@putReg_other _ RCX RAX _ ltac:(discriminate)).
    rewrite (@putReg_other _ R14 RAX _ ltac:(discriminate)).
    exact (mode_flag d mode af1 Range).
  - unfold marked. rewrite size_flag.
    cbn [regs setReg]. now rewrite putReg_same.
Qed.

End X64MainMapFlags.
Print Assumptions X64MainMapFlags.classified.
