(** Constant-count shifts and the compiler's multiplication-by-power-of-two
    optimization, with the immediate mask and 64-bit overflow accounted for. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout X64Hoare
  X64Frames X64CompilerBin AguaLCompilerLeaf AguaLCompilerCompose.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout X64Hoare X64Frames
  X64CompilerBin AguaLCompilerLeaf AguaLCompilerCompose.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLCompilerShift.
Definition shiftImmediate (left : bool) z := Shift (if left then Shl else Shr) (Reg RAX) (CImm z).
Definition shifted (left : bool) a z := W
  (if left then Z.shiftl (U a) (z mod 64) else Z.shiftr (U a) (z mod 64)).
Theorem shiftImmediate_interp A left z d labels pc (next : data -> effect A) jump Q :
  (forall t, Result d t RAX (shifted left (regs d RAX) z) -> All Q (next t)) ->
  All Q (interp labels pc (shiftImmediate left z) d next jump).
Proof.
  intro N; unfold shiftImmediate; cbn [interp]; rewrite readReg64; cbn [shiftCount].
  destruct (z mod 64 =? 0) eqn:E.
  - rewrite writeReg64; apply N. unfold shifted; apply Z.eqb_eq in E; rewrite E.
    destruct left; rewrite ?Z.shiftl_0_r,?Z.shiftr_0_r,W_U; apply result_one_no_flags.
  - cbn [All]; intro af. destruct (z mod 64 =? 1).
    + rewrite writeReg64; apply N; destruct left; apply result_one.
    + cbn [All]; intro ofl; rewrite writeReg64; apply N; destruct left; apply result_one.
Qed.
Theorem shiftImmediate_correct left z d :
  Triple [Instruction (shiftImmediate left z)] (fun t=>t=d)
    (fun t=>ValueFrame emptyRegion d t (shifted left (regs d RAX) z)).
Proof.
  intros p h k s K C E N; subst s. eapply ev_instruction; [eapply segment_instruction; exact C|].
  apply shiftImmediate_interp; intros t R; cbn [All].
  replace (Datatypes.S k) with (k+1)%nat by lia. apply N,frame_binResult,R.
Qed.
Lemma shifted_mod left a z : shifted left a (z mod 64)=shifted left a z.
Proof. unfold shifted; rewrite Z.mod_mod by lia; reflexivity. Qed.
Lemma log2_nat n : Z.log2 (Z.of_nat n)=Z.of_nat (Nat.log2 n).
Proof.
  destruct n as [|n]; [reflexivity|].
  apply Z.log2_unique; [lia|].
  pose proof (Nat.log2_spec (Datatypes.S n) ltac:(lia)) as [L H].
  apply Nat2Z.inj_le in L; apply Nat2Z.inj_lt in H.
  rewrite !Nat2Z.inj_pow in L,H. rewrite !Nat2Z.inj_succ in H.
  split; [exact L|]. rewrite Nat2Z.inj_succ; exact H.
Qed.
Lemma log2_word w : 0<=Z.log2 (U w)<64.
Proof.
  split; [apply Z.log2_nonneg|]. pose proof (U_range w) as R.
  destruct (Z.eq_dec (U w) 0) as [E|E]; [rewrite E; cbn; lia|].
  apply (proj1 (Z.log2_lt_pow2 (U w) 64 ltac:(lia))). exact (proj2 R).
Qed.
Lemma strength_reduce a w : U w=2^Z.log2 (U w) ->
  shifted true a (Z.log2 (U w))=evalBin BMul a w.
Proof.
  intro E; unfold shifted; rewrite Z.mod_small by apply log2_word.
  rewrite Z.shiftl_mul_pow2 by apply Z.log2_nonneg.
  cbn [evalBin]; unfold mul; now rewrite <-E.
Qed.
Theorem multiply_power_of_two_correct d w : U w=2^Z.log2 (U w) ->
  Triple [Instruction (shiftImmediate true (Z.log2 (U w)))] (fun t=>t=d)
    (fun t=>ValueFrame emptyRegion d t (evalBin BMul (regs d RAX) w)).
Proof.
  intro E; rewrite <-strength_reduce by exact E; apply shiftImmediate_correct.
Qed.
Print Assumptions multiply_power_of_two_correct.
End AguaLCompilerShift.
