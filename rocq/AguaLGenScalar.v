(** Structural correctness of the optimized register-stack generator on
    arbitrary scalar trees. This includes all arithmetic and comparison
    optimizations and arbitrary available destination/scratch registers. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout X64Hoare X64CompilerBin X64RegFrame
  AguaL AguaLCompilerLeaf AguaLOperands AguaLLeafObservation AguaLTemps AguaLCompileExpr AguaLCompilerBool
  AguaLExprFacts AguaLExprInputs AguaLExprBinary AguaLGenPrimitive AguaLGen AguaLGenObserve
  AguaLGenContract AguaLGenBin AguaLGenCompare.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout X64Hoare X64CompilerBin X64RegFrame
  AguaLCompilerLeaf AguaLOperands AguaLLeafObservation AguaLTemps AguaLCompileExpr AguaLCompilerBool
  AguaLExprFacts AguaLExprInputs AguaLExprBinary AguaLGenPrimitive AguaLGen AguaLGenObserve
  AguaLGenContract AguaLGenBin AguaLGenCompare.
Set Implicit Arguments.
Module AguaLGenScalar.
Definition materializeTo cc dst tmp := [movRI dst (W 0);movRI tmp (W 1);Instruction (Cmov cc dst (Reg tmp))].
Definition materializedTo cc dst tmp d :=
  setReg (setReg (setReg d dst (W 0)) tmp (W 1)) dst (boolWord (test cc (status d))).
Lemma materializedTo_frame cc dst tmp d :
  RegValue (allowed dst [tmp]) d (materializedTo cc dst tmp d) dst (boolWord (test cc (status d))).
Proof.
  constructor; [constructor|]; unfold materializedTo; cbn [regs dmem zmms setReg]; try reflexivity.
  - intros r Free; unfold allowed in Free; cbn [In] in Free.
    repeat rewrite putReg_other by (intro E; apply Free; subst r; auto); reflexivity.
  - apply putReg_same.
Qed.
Theorem materializeTo_correct cc dst tmp d : dst<>tmp ->
  Triple (materializeTo cc dst tmp) (fun t=>t=d)
    (fun t=>RegValue (allowed dst [tmp]) d t dst (boolWord (test cc (status d)))).
Proof.
  intros Different p h k t K Code Same N; subst t.
  change (Segment p k [Instruction (Mov64 (Reg dst) (Imm 0));Instruction (Mov64 (Reg tmp) (Imm 1));Instruction (Cmov cc dst (Reg tmp))]) in Code.
  eapply ev_movRI; [eapply segment_instruction; exact Code|].
  eapply ev_movRI; [eapply segment_instruction; exact (segment_tail Code)|].
  eapply ev_cmovRR; [eapply segment_instruction; exact (segment_tail (segment_tail Code))|].
  cbn [machine regs status setReg]; rewrite putReg_same,putReg_other,putReg_same by exact Different.
  change (Eventually (hostExecutable h) K (State (materializedTo cc dst tmp d) (addrOf h (Datatypes.S (Datatypes.S (Datatypes.S k)))))).
  replace (Datatypes.S (Datatypes.S (Datatypes.S k))) with (k+3)%nat by lia; apply N,materializedTo_frame.
Qed.
Lemma gen_simple c e dst fr : isSimple e=true -> gen c e dst fr=loadInto (leafContext (core c)) dst e.
Proof. destruct e; cbn [isSimple]; intro H; try discriminate; reflexivity. Qed.
Theorem gen_leaf_correct c w l e : isSimple e=true -> Correct c w l e.
Proof.
  intros Simple dst fr d value code G E P.
  rewrite gen_simple in G by exact Simple.
  eapply triple_weaken; [intros t Same; exact Same| |eapply loadInto_reg_correct;
    [exact G|eapply facts_simple; [exact (pre_source P)|exact Simple|exact E]]].
  intros t V; eapply rv_weaken; [apply one_allowed|exact V].
Qed.
Theorem gen_scalar_correct c w l e : Scalar e -> Correct c w l e.
Proof.
  intro S; induction S as [e Simple|op a b SA IHA SB IHB|op a b SA IHA SB IHB].
  - apply gen_leaf_correct,Simple.
  - intros dst fr d value code G E P; cbn [AguaL.evalE] in E.
    destruct (AguaL.evalE a l) as [va|err] eqn:EA; [|discriminate].
    destruct (AguaL.evalE b l) as [vb|err] eqn:EB; [|discriminate].
    cbn [AguaL.bind] in E; inversion E; subst value.
    eapply genBin_correct; [exact IHA|exact IHB|exact EA|exact EB|exact G|exact P].
  - intros dst fr d value code G E P; cbn [AguaL.evalE] in E.
    destruct (AguaL.evalE a l) as [va|err] eqn:EA; [|discriminate].
    destruct (AguaL.evalE b l) as [vb|err] eqn:EB; [|discriminate].
    cbn [AguaL.bind] in E; inversion E; subst value.
    destruct fr as [|tmp rest]; [discriminate|].
    cbn [gen] in G; destruct (genCmp (core c) op a b (gen c a) (gen c b) (dst::tmp::rest)) as [[cc prefix]|] eqn:C; [|discriminate].
    cbn [option_map] in G; inversion G; subst code.
    pose proof (@genCmp_correct c w l op a b IHA IHB dst (tmp::rest) d va vb cc prefix EA EB C P) as Prefix.
    eapply triple_bind; [exact Prefix|]; intros dp [F Value].
    pose proof (pre_distinct P) as ND; inversion ND as [|? ? Ndst NDrest]; subst.
    assert (Different : dst<>tmp) by (intro H; apply Ndst; left; symmetry; exact H).
    eapply triple_weaken; [intros t Same; exact Same| |apply materializeTo_correct,Different].
    intros out V; constructor.
    + eapply frame_continue; [exact F|exact (rv_frame V)|]. unfold allowed; cbn [In]; tauto.
    + rewrite <-Value; exact (rv_value V).
Qed.
Print Assumptions gen_scalar_correct.
End AguaLGenScalar.
