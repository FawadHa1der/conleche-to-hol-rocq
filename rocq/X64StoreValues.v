(** Exact stores of arbitrary word operands and low32 register values.
    Truncation commutes with the concrete byte-store recursion, so the
    source update relation can use the original source word directly. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Memory X64Layout X64Hoare
  X64Frames X64RegFrame X64FullFrame AguaLOperands.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Memory X64Layout X64Hoare
  X64Frames X64RegFrame X64FullFrame AguaLOperands.
Open Scope Z_scope.
Set Implicit Arguments.
Module X64StoreValues.
Lemma store_mod n m a z : store n m a (z mod bytesModulus n)=store n m a z.
Proof.
  revert m a z; induction n; intros m a z; [reflexivity|].
  change (store n (putByte m a (B (z mod (256*bytesModulus n)))) (add a (W 1)) ((z mod (256*bytesModulus n))/256)=
    store n (putByte m a (B z)) (add a (W 1)) (z/256)).
  assert (Byte : B (z mod (256*bytesModulus n))=B z).
  { apply (unsigned_injective 8); change (UB (B (z mod (256*bytesModulus n)))=UB (B z)); rewrite !UB_B.
    apply Z.mod_mod_divide; exists (bytesModulus n); ring. }
  rewrite Byte; replace ((z mod (256*bytesModulus n))/256) with ((z/256) mod bytesModulus n); [apply IHn|].
  rewrite Z.rem_mul_r by (try lia; apply bytesModulus_pos).
  replace (256*((z/256) mod bytesModulus n)) with (((z/256) mod bytesModulus n)*256) by ring.
  rewrite Z.div_add by lia; rewrite (Z.div_small (z mod 256) 256 (Z.mod_pos_bound z 256 ltac:(lia))); lia.
Qed.
Definition storedValue n d a v := setMem d (store n (dmem d) (addr d a) (U v)).
Theorem word_store_exact a o d v : operandValue d o=Some v ->
  (exists old,load 8 (dmem d) (addr d a)=Some old) ->
  Triple [Instruction (Mov64 (Mem a) o)] (fun t=>t=d) (fun t=>t=storedValue 8 d a v).
Proof.
  intros Value Owned p h k t K Code Same Next; subst t; eapply ev_instruction; [eapply segment_instruction; exact Code|].
  cbn [interp]; eapply readOp_value; [exact Value|]; cbn [writeRM]; apply writeMem_wp; split; [exact Owned|].
  cbn [All]; replace (Datatypes.S k) with (k+1)%nat by lia; apply Next; reflexivity.
Qed.
Theorem dword_store_exact a r d : (exists old,load 4 (dmem d) (addr d a)=Some old) ->
  Triple [Instruction (Mov32 (Mem a) (Reg r))] (fun t=>t=d) (fun t=>t=storedValue 4 d a (regs d r)).
Proof.
  intros Owned p h k t K Code Same Next; subst t; eapply ev_instruction; [eapply segment_instruction; exact Code|].
  cbn [interp readRM writeRM]; apply writeMem_wp; split; [exact Owned|].
  rewrite U_W,Z.mod_small.
  - cbn [All]; change (Eventually (hostExecutable h) K (State (setMem d (store 4 (dmem d) (addr d a) (U (regs d r) mod bytesModulus 4))) (addrOf h (Datatypes.S k)))).
    rewrite store_mod; replace (Datatypes.S k) with (k+1)%nat by lia; apply Next; reflexivity.
  - change (0<=U (regs d r) mod 4294967296<wordModulus).
    pose proof (Z.mod_pos_bound (U (regs d r)) 4294967296 ltac:(lia)); unfold wordModulus; lia.
Qed.
Theorem store_value_frame n d a v : FullFrame (fun _=>False) (region (addr d a) n) d (storedValue n d a v).
Proof.
  constructor; [reflexivity| |reflexivity].
  intros q Not; apply store_outside; intros i I Eq; apply Not; exists i; auto.
Qed.
Print Assumptions dword_store_exact.
End X64StoreValues.
