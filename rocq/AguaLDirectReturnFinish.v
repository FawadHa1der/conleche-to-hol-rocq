(** The first return value can be evaluated last without clobbering results
    already produced by retRegs. This follows from the actual retFree filter
    and the fixed six-register ABI, including scratch-register exclusion. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Frames X64RegFrame AguaL AguaLGenContract AguaLGenStoreValue
  AguaLCompileContext AguaLCompileValues AguaLGenInto AguaLValueRefinement AguaLRegisterArgsFacts
  AguaLResultRegisters AguaLDirectReturnFacts AguaLDirectReturnContract.
Import ListNotations X64Words X64 X64Frames X64RegFrame AguaLGenContract AguaLGenStoreValue
  AguaLCompileContext AguaLCompileValues AguaLGenInto AguaLValueRefinement AguaLRegisterArgsFacts
  AguaLResultRegisters AguaLDirectReturnFacts AguaLDirectReturnContract.
Set Implicit Arguments.
Module AguaLDirectReturnFinish.
Theorem direct_final_rax_pre c w l d first fr i budget : DirectPre c w l d first [] fr i budget ->
  RaxPre c w l d first (without RAX fr) budget.
Proof.
  intro P; split; [eapply direct_expr_pre; [exact P|now left]|].
  pose proof (direct_pool P (or_introl eq_refl)) as Pool.
  assert (Subset : forall q,allowed RAX (without RAX fr) q -> In q (pool c)).
  { intros q [Eq|Q]; [subst q; apply scratch_in_pool; unfold scratch; auto|apply (direct_subset P); eapply without_member,Q]. }
  constructor.
  - apply without_distinct,(direct_distinct P).
  - intro Q; exact (pool_table Pool (Subset R15 Q)).
  - intros x X Q; exact (pool_tier Pool X (Subset RSI Q)).
  - exact (pool_source Pool).
  - eapply AguaLGenObserve.AguaLGenObserve.regSafe_mono; [exact Subset|exact (pool_registers Pool)].
  - exact (pool_cache Pool).
  - exact (pool_relative Pool).
Qed.
Lemma earlier_result_free_rax es fr i j : (1<=i)%nat -> (i+List.length es<=maxRes)%nat -> (i<=j<i+List.length es)%nat ->
  ~valueRegs RAX (without RAX (retFree fr i es)) (resReg j).
Proof.
  intros Positive Bound J [[Eq|Member]|Scratch].
  - assert (S : scratch (resReg j)) by (unfold scratch; auto); eapply (@positive_result_nonscratch j); [lia|exact S].
  - pose proof (@retFree_avoids es fr i (resReg j) (@without_member RAX (resReg j) (retFree fr i es) Member) j J) as Neq; apply Neq; reflexivity.
  - eapply (@positive_result_nonscratch j); [lia|exact Scratch].
Qed.
Lemma result_before_zero start n j : (j<start)%nat -> (start+n<=maxRes)%nat -> ~resultRegs start n (resReg j).
Proof.
  intros Before Bound [k [K Eq]]; assert (j=k) by (apply resReg_distinct; [lia|lia|exact Eq]); lia.
Qed.
Print Assumptions direct_final_rax_pre.
End AguaLDirectReturnFinish.
