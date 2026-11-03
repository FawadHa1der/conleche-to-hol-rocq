(** The six concrete result registers and exact zeroRes lowering. The
    distinctness bound is explicit because resReg intentionally saturates
    at R11 outside the register-result range. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Hoare X64RegFrame AguaLGenContract AguaLCompileContext AguaLCompileValues.
Import ListNotations X64Words X64 X64Hoare X64RegFrame AguaLGenContract AguaLCompileContext AguaLCompileValues.
Set Implicit Arguments.
Module AguaLResultRegisters.
Lemma resReg_distinct i j : (i<maxRes)%nat -> (j<maxRes)%nat -> resReg i=resReg j -> i=j.
Proof.
  unfold maxRes; do 6 (destruct i as [|i]; [do 6 (destruct j as [|j]; [cbn [resReg]; intros; congruence || lia|]); intros; lia|]); intros; lia.
Qed.
Lemma resReg_reserved i : resReg i<>RSP /\ resReg i<>R15 /\ resReg i<>R14 /\ resReg i<>RCX /\ resReg i<>RDX.
Proof. do 5 (destruct i as [|i]; [cbn [resReg]; repeat split; discriminate|]); cbn [resReg]; repeat split; discriminate. Qed.
Definition resultRegs i n r := exists j,(i<=j<i+n)%nat /\ r=resReg j.
Lemma zeroRes_empty d i : Triple (zeroRes i 0) (fun t=>t=d) (fun t=>t=d).
Proof. apply triple_nil. Qed.
Lemma result_regs_tail i n q : resultRegs (i+1) n q -> resultRegs i (Datatypes.S n) q.
Proof. intros [j [J Q]]; exists j; split; [lia|exact Q]. Qed.
Lemma result_regs_head i n q : oneReg (resReg i) q -> resultRegs i (Datatypes.S n) q.
Proof. intro Q; exists i; split; [lia|exact Q]. Qed.
Lemma earlier_result_free i n : (i+Datatypes.S n<=maxRes)%nat -> ~resultRegs (i+1) n (resReg i).
Proof. intros Fit [j [Range Eq]]; assert (i=j) by (apply resReg_distinct; [lia|lia|exact Eq]); lia. Qed.
Theorem zeroRes_correct n : forall i d,(i+n<=maxRes)%nat ->
  Triple (zeroRes i n) (fun t=>t=d)
    (fun t=>RegFrame (resultRegs i n) d t /\ forall j,(i<=j<i+n)%nat -> regs t (resReg j)=W 0).
Proof.
  induction n as [|n IH]; intros i d Bound.
  - eapply triple_weaken with (Q:=fun t=>t=d); [intros t Eq; exact Eq| |apply triple_nil].
    intros t Eq; subst t; split; [apply rf_refl|intros j J; lia].
  - cbn [zeroRes]; change (Triple ([AguaLCompileExpr.AguaLCompileExpr.movRI (resReg i) (W 0)]++zeroRes (i+1) n) (fun t=>t=d)
      (fun t=>RegFrame (resultRegs i (Datatypes.S n)) d t /\ forall j,(i<=j<i+Datatypes.S n)%nat -> regs t (resReg j)=W 0)).
    eapply triple_bind with (Q:=fun t=>t=setReg d (resReg i) (W 0)).
    + eapply triple_weaken with (P:=fun t=>setReg t (resReg i) (W 0)=setReg d (resReg i) (W 0))
        (Q:=fun t=>t=setReg d (resReg i) (W 0)); [intros t Eq; subst t; reflexivity|intros t Eq; exact Eq|exact (@triple_movRI (resReg i) 0 (fun t=>t=setReg d (resReg i) (W 0)))].
    + intros ds Eq; subst ds; eapply triple_weaken; [intros t Eq; exact Eq| |apply IH; lia].
      intros t [F Values]; split.
      * eapply frame_continue; [eapply rf_weaken; [apply result_regs_head|apply rf_reg]|exact F|apply result_regs_tail].
      * intros j J; destruct (Nat.eq_dec j i) as [Eq|Neq].
        -- subst j; rewrite (rf_regs F (resReg i) (@earlier_result_free i n Bound)); apply putReg_same.
        -- apply Values; lia.
Qed.
Print Assumptions zeroRes_correct.
End AguaLResultRegisters.
