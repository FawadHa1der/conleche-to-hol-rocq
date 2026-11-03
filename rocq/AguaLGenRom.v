(** Source-to-instruction correctness of generated ROM reads. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64RegFrame AguaL AguaLCompilerLeaf
  AguaLCompileExpr AguaLCompilerLoad AguaLCompilerRead AguaLArrayMemory AguaLHeapView AguaLExprFacts
  AguaLGen AguaLGenObserve AguaLGenContract AguaLGenReadPrimitive.
Import ListNotations X64Words X64 X64Parse X64Hoare X64RegFrame AguaLCompilerLeaf
  AguaLCompileExpr AguaLCompilerLoad AguaLCompilerRead AguaLArrayMemory AguaLHeapView AguaLExprFacts
  AguaLGen AguaLGenObserve AguaLGenContract AguaLGenReadPrimitive.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLGenRom.
Lemma rom_index_address d r off : addr d (Addr R15 (Some (r,Sc1)) off)=
  W (U (descriptor d off)+U (regs d r)).
Proof.
  unfold descriptor,slot,addr; cbn [base index displacement scaleZ].
  rewrite Z.add_0_r,U_W,W_add_mod; apply (f_equal W); ring.
Qed.
Theorem gen_rom_correct c w l xs i : Correct c w l i -> Correct c w l (AguaL.Ldc xs i).
Proof.
  intros IH dst fr d value code G E P; cbn [AguaL.evalE] in E.
  destruct (AguaL.evalE i l) as [j|err] eqn:EI; [|discriminate].
  cbn [AguaL.bind] in E; unfold AguaL.ldc,AguaL.mapResult,AguaL.checked in E.
  destruct (AguaL.getZ xs (U j)) as [b|] eqn:Read; [|discriminate].
  cbn [AguaL.bind] in E; inversion E; subst value.
  destruct (pre_source P) as [FI [Fit Bytes]]; pose proof (pre_registers P) as SI.
  pose proof (@getZ_bound byte _ _ _ Read) as Bound.
  cbn [gen] in G; destruct (gen c i dst fr) as [ci|] eqn:GI; [|discriminate].
  cbn [option_map] in G; inversion G; subst code.
  pose proof (IH dst fr d j ci GI EI (pre_initial_child i P FI SI)) as Index.
  eapply triple_bind; [exact Index|]; intros di V.
  eapply triple_bind; [eapply checkImm_correct; [exact Fit|rewrite (rv_value V); exact (proj2 Bound)]|].
  intros dg Guard.
  assert (Root : RegFrame (allowed dst fr) d dg).
  { eapply frame_continue; [exact (rv_frame V)|exact Guard|unfold noRegs; tauto]. }
  assert (Reg : regs dg dst=j) by (rewrite (rf_regs Guard dst ltac:(unfold noRegs; tauto)); exact (rv_value V)).
  change (Triple [readAny Read8 dst (Addr R15 (Some (dst,Sc1)) (romOffset (core c) xs))]
    (fun t=>t=dg) (fun t=>RegValue (allowed dst fr) d t dst (W (UB b)))).
  eapply triple_weaken; [intros t Same; exact Same| |eapply readAny_correct].
  - intros out R; constructor; [eapply frame_continue; [exact Root|exact (rv_frame R)|apply one_allowed]|exact (rv_value R)].
  - rewrite rom_index_address,Reg,(rf_memory Root),(descriptor_regFrame _ Root (pre_table_reg P)).
    rewrite U_W,Z.mod_small by (pose proof (UB_range b); unfold wordModulus; lia).
    eapply byte_array_read; eauto.
Qed.
Print Assumptions gen_rom_correct.
End AguaLGenRom.
