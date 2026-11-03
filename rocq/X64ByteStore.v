(** Concrete low-byte register stores: the actual Mov8 instruction checks
    ownership, writes exactly one truncated byte, and preserves all registers,
    flags, vectors, and every other byte, including at wrapping addresses. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Memory X64Layout X64Hoare X64Ownership.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Memory X64Layout X64Hoare X64Ownership.
Open Scope Z_scope.
Set Implicit Arguments.
Module X64ByteStore.
Lemma byte_mod z : B (z mod 256)=B z.
Proof. apply ofZ_mod. Qed.
Lemma store_one_mod m a z : store 1 m a (z mod 256)=store 1 m a z.
Proof. change (putByte m a (B (z mod 256))=putByte m a (B z)); rewrite byte_mod; reflexivity. Qed.
Definition storedByte d a src := setMem d (store 1 (dmem d) (addr d a) (U (regs d src))).
Theorem ev_mov8 e Q s n a src old : fetch e (pc s)=Some (Mov8 a src,n) ->
  load 1 (dmem (machine s)) (addr (machine s) a)=Some old ->
  Eventually e Q (State (storedByte (machine s) a src) n) -> Eventually e Q s.
Proof.
  intros H Owned Next; eapply ev_instruction; [exact H|].
  cbn [interp readRM]; apply writeMem_wp; split; [eauto|].
  unfold storedByte in Next; rewrite U_W, Z.mod_small, store_one_mod; [exact Next|].
  change (0 <= U (regs (machine s) src) mod 256 < wordModulus).
  pose proof (Z.mod_pos_bound (U (regs (machine s) src)) 256 ltac:(lia)); unfold wordModulus; lia.
Qed.
Theorem triple_mov8 a src : Triple [Instruction (Mov8 a src)]
  (fun d=>exists old,load 1 (dmem d) (addr d a)=Some old)
  (fun _=>True).
Proof.
  intros p h k d K Code [old Owned] Next; eapply ev_mov8; [eapply segment_instruction; exact Code|exact Owned|].
  replace (Datatypes.S k) with (k+1)%nat by lia; apply Next; exact I.
Qed.
Theorem mov8_exact a src d : (exists old,load 1 (dmem d) (addr d a)=Some old) ->
  Triple [Instruction (Mov8 a src)] (fun t=>t=d) (fun t=>t=storedByte d a src).
Proof.
  intros [old Owned] p h k t K Code Eq Next; subst t; eapply ev_mov8;
    [eapply segment_instruction; exact Code|exact Owned|].
  replace (Datatypes.S k) with (k+1)%nat by lia; apply Next; reflexivity.
Qed.
Theorem byte_store_here d a src : dmem (storedByte d a src) (addr d a)=Some (B (U (regs d src))).
Proof. apply putByte_same. Qed.
Theorem byte_store_other d a src q : q<>addr d a -> dmem (storedByte d a src) q=dmem d q.
Proof. apply putByte_other. Qed.
Theorem byte_store_registers d a src : regs (storedByte d a src)=regs d /\
  status (storedByte d a src)=status d /\ zmms (storedByte d a src)=zmms d.
Proof. repeat split; reflexivity. Qed.
Print Assumptions mov8_exact.
End X64ByteStore.
