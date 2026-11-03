(** Concrete cmpIn/cmpSimple lowering, including swapped operands and Boolean
    materialization. These are the optimized branches of actual compileE. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words X64 X64Parse X64Proofs X64Layout X64Hoare X64Frames
  AguaL AguaLOperands AguaLLeafObservation AguaLCompilerLeaf AguaLCompilerCmp
  AguaLCompilerBool AguaLCompilerCompose AguaLCompileExpr.
Import ListNotations X64Words X64 X64Parse X64Proofs X64Layout X64Hoare X64Frames
  AguaLOperands AguaLLeafObservation AguaLCompilerLeaf AguaLCompilerCmp
  AguaLCompilerBool AguaLCompilerCompose AguaLCompileExpr.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLCompilerCompare.
Lemma neg_leb_swap x y : negb (y<=?x)=(x<?y).
Proof.
  destruct (y<=?x) eqn:A; destruct (x<?y) eqn:B; cbn; try reflexivity;
    try apply Z.leb_le in A; try apply Z.leb_gt in A;
    try apply Z.ltb_lt in B; try apply Z.ltb_ge in B; exfalso; lia.
Qed.
Lemma neg_ltb_swap x y : negb (y<?x)=(x<=?y).
Proof.
  destruct (y<?x) eqn:A; destruct (x<=?y) eqn:B; cbn; try reflexivity;
    try apply Z.ltb_lt in A; try apply Z.ltb_ge in A;
    try apply Z.leb_le in B; try apply Z.leb_gt in B; exfalso; lia.
Qed.
Theorem swapCC_correct c a b : test (swapCC c) (subFlags b a (sub b a))=AguaL.evalCmp c a b.
Proof.
  destruct c; cbn [swapCC AguaL.evalCmp].
  - rewrite cmp_equal; unfold eqb; apply Z.eqb_sym.
  - rewrite cmp_not_equal; unfold eqb; now rewrite Z.eqb_sym.
  - change (test (negCC (cmpCC AguaL.Ule)) (subFlags b a (sub b a))=(U a<?U b)).
    rewrite test_negCC,cmpCC_correct; apply neg_leb_swap.
  - rewrite cmp_unsigned_above_equal; apply neg_ltb_swap.
  - change (test (negCC (cmpCC AguaL.Sle)) (subFlags b a (sub b a))=(S a<?S b)).
    rewrite test_negCC,cmpCC_correct; apply neg_leb_swap.
  - change (test (negCC (cmpCC AguaL.Slt)) (subFlags b a (sub b a))=(S a<=?S b)).
    rewrite test_negCC,cmpCC_correct; apply neg_ltb_swap.
Qed.
Theorem cmp_operand_correct m o d a b :
  operandValue d (RM m)=Some a -> operandValue d o=Some b ->
  Triple [Instruction (Cmp m o)] (fun t=>t=d)
    (fun t=>t=setFlags d (subFlags a b (sub a b))).
Proof.
  intros L R p h k s K C E N; subst s.
  eapply ev_instruction; [eapply segment_instruction; exact C|]. cbn [interp].
  change (All (Eventually (hostExecutable h) K)
    (readOp d (RM m) (fun a s=>readOp s o (fun b s=>
      Done (State (setFlags s (subFlags a b (sub a b))) (addrOf h (Datatypes.S k))))))).
  eapply readOp_value; [exact L|]. eapply readOp_value; [exact R|]. cbn [All].
  replace (Datatypes.S k) with (k+1)%nat by lia; apply N; reflexivity.
Qed.
Definition materialized cc d :=
  setReg (setReg (setReg d RAX (W 0)) RDX (W 1)) RAX (boolWord (test cc (status d))).
Lemma materialized_frame cc d :
  ValueFrame emptyRegion d (materialized cc d) (boolWord (test cc (status d))).
Proof.
  constructor; [constructor|]; unfold materialized; cbn [regs dmem zmms setReg]; try reflexivity.
  intros r H; unfold scratch in H; repeat rewrite putReg_other by tauto; reflexivity.
Qed.
Theorem materialize_correct cc d : Triple (materialize cc) (fun t=>t=d)
  (fun t=>ValueFrame emptyRegion d t (boolWord (test cc (status d)))).
Proof.
  intros p h k s K C E N; subst s.
  change (Segment p k [Instruction (Mov64 (Reg RAX) (Imm 0));
    Instruction (Mov64 (Reg RDX) (Imm 1));Instruction (Cmov cc RAX (Reg RDX))]) in C.
  eapply ev_movRI; [eapply segment_instruction; exact C|].
  eapply ev_movRI; [eapply segment_instruction; exact (segment_tail C)|].
  eapply ev_cmovRR; [eapply segment_instruction; exact (segment_tail (segment_tail C))|].
  cbn [machine status regs setReg]; rewrite putReg_same,putReg_other,putReg_same by discriminate.
  change (Eventually (hostExecutable h) K (State (materialized cc d) (addrOf h (Datatypes.S (Datatypes.S (Datatypes.S k)))))).
  replace (Datatypes.S (Datatypes.S (Datatypes.S k))) with (k+3)%nat by lia.
  apply N,materialized_frame.
Qed.
Theorem cmp_materialize_correct cc m o d a b wanted :
  operandValue d (RM m)=Some a -> operandValue d o=Some b ->
  test cc (subFlags a b (sub a b))=wanted ->
  Triple (Instruction (Cmp m o)::materialize cc) (fun t=>t=d)
    (fun t=>ValueFrame emptyRegion d t (boolWord wanted)).
Proof.
  intros L R V p h k s K C E N; subst s.
  eapply cmp_operand_correct; [exact L|exact R| |reflexivity|].
  - eapply segment_app_left with (b:=materialize cc); exact C.
  - intros t E; subst t. cbn [List.length]. replace (k+1)%nat with (Datatypes.S k) by lia.
    eapply materialize_correct; [exact (segment_tail C)|reflexivity|].
    intros out F.
    assert (VF : ValueFrame emptyRegion d out (boolWord wanted)).
    { constructor.
      - eapply frame_weaken; [|eapply frame_trans; [apply (frame_setFlags emptyRegion)|exact (value_frame F)]].
        unfold union,emptyRegion; tauto.
      - rewrite <-V; exact (value_rax F). }
    specialize (N out VF). change (Eventually (hostExecutable h) K (State out (addrOf h (k+4)))) in N.
    replace (Datatypes.S k+List.length (materialize cc))%nat with (k+4)%nat by (cbn [materialize List.length]; lia).
    exact N.
Qed.
Theorem cmpIn_correct ctx c a b cc i d va vb :
  cmpIn ctx c a b=Some (cc,i) -> Ready (leafContext ctx) a d va -> Ready (leafContext ctx) b d vb ->
  Triple (i::materialize cc) (fun t=>t=d)
    (fun t=>ValueFrame emptyRegion d t (boolWord (AguaL.evalCmp c va vb))).
Proof.
  unfold cmpIn; intros C A B.
  destruct (simpleOp (leafContext ctx) a) as [oa|] eqn:SA; [|discriminate].
  destruct (simpleOp (leafContext ctx) b) as [ob|] eqn:SB; [|destruct oa; discriminate].
  pose proof (@simpleOp_ready _ _ _ _ _ A SA) as VA.
  pose proof (@simpleOp_ready _ _ _ _ _ B SB) as VB.
  destruct oa as [ma|za].
  - destruct (cmpOk ma ob); [|discriminate]. inversion C; subst cc i.
    eapply cmp_materialize_correct; [exact VA|exact VB|apply cmpCC_correct].
  - destruct ob as [mb|zb]; [|discriminate].
    destruct (cmpOk mb (Imm za)); [|discriminate]. inversion C; subst cc i.
    eapply cmp_materialize_correct; [exact VB|exact VA|apply swapCC_correct].
Qed.
Print Assumptions cmpIn_correct.
Theorem cmpSimple_correct ctx c b code d vb :
  cmpSimple ctx b=Some code -> Ready (leafContext ctx) b d vb ->
  Triple (code++materialize (cmpCC c)) (fun t=>t=d)
    (fun t=>ValueFrame emptyRegion d t (boolWord (AguaL.evalCmp c (regs d RAX) vb))).
Proof.
  unfold cmpSimple; destruct (simpleOp (leafContext ctx) b) as [o|] eqn:O.
  - intros C R; inversion C; subst code. cbn [List.app].
    eapply cmp_materialize_correct; [reflexivity|eapply simpleOp_ready; eauto|apply cmpCC_correct].
  - destruct (loadInto (leafContext ctx) RCX b) as [cs|] eqn:L; [|discriminate].
    cbn [option_map]; intros C R; inversion C; subst code.
    rewrite <-List.app_assoc; cbn [List.app].
    intros p h k s K H E N; subst s.
    eapply loadInto_ready_correct; [exact L|exact R|eapply segment_app_left; exact H|reflexivity|].
    intros t E; subst t.
    eapply (@cmp_materialize_correct (cmpCC c) (Reg RAX) (RM (Reg RCX)) (setReg d RCX vb)
      (regs d RAX) vb (AguaL.evalCmp c (regs d RAX) vb)).
    + cbn [operandValue regs setReg]; now rewrite putReg_other by discriminate.
    + cbn [operandValue regs setReg]; now rewrite putReg_same.
    + apply cmpCC_correct.
    + eapply segment_app_right; exact H.
    + reflexivity.
    + intros out F.
      assert (VF : ValueFrame emptyRegion d out (boolWord (AguaL.evalCmp c (regs d RAX) vb))).
      { constructor; [|exact (value_rax F)].
        eapply frame_weaken; [|eapply frame_trans;
          [apply (@frame_setReg emptyRegion d RCX vb); unfold scratch; auto|exact (value_frame F)]].
        unfold union,emptyRegion; tauto. }
      specialize (N out VF); rewrite List.length_app in N.
      replace (k+(List.length cs+List.length (Instruction (Cmp (Reg RAX) (RM (Reg RCX)))::materialize (cmpCC c))))%nat
        with (k+List.length cs+List.length (Instruction (Cmp (Reg RAX) (RM (Reg RCX)))::materialize (cmpCC c)))%nat in N by lia.
      exact N.
Qed.
Print Assumptions cmpSimple_correct.
Definition reloadCmp c tmp := [Instruction (Mov64 (Reg RCX) (RM (Reg RAX)));
  Instruction (Mov64 (Reg RAX) (RM (Mem (slot RSP tmp))))]++cmpValueCode c.
Theorem reloadCmp_correct c tmp d a b :
  load 8 (dmem d) (addr d (slot RSP tmp))=Some (U a) -> regs d RAX=b ->
  Triple (reloadCmp c tmp) (fun t=>t=d)
    (fun t=>ValueFrame emptyRegion d t (boolWord (AguaL.evalCmp c a b))).
Proof.
  intros L V p h k s K C E N; subst s; unfold reloadCmp in C.
  eapply ev_movRR; [eapply segment_instruction; exact C|].
  eapply ev_movRM; [eapply segment_instruction; exact (segment_tail C)| |].
  - cbn [machine dmem setReg].
    replace (addr (setReg d RCX (regs d RAX)) (slot RSP tmp)) with (addr d (slot RSP tmp)).
    + exact L.
    + symmetry; apply (slot_rsp_frame (A:=emptyRegion)); apply frame_setReg; unfold scratch; auto.
  - rewrite W_U. eapply cmpValueCode_correct; [exact (segment_tail (segment_tail C))|reflexivity|].
    intros out F.
    assert (VF : ValueFrame emptyRegion d out (boolWord (AguaL.evalCmp c a b))).
    { constructor.
      - eapply frame_weaken; [|eapply frame_trans; [apply frame_two_moves|exact (value_frame F)]].
        unfold union,emptyRegion; tauto.
      - pose proof (value_rax F) as W. cbn [machine regs setReg] in W.
        rewrite putReg_same,putReg_other,putReg_same,V in W by discriminate; exact W. }
    specialize (N out VF). change (Eventually (hostExecutable h) K (State out (addrOf h (k+6)))) in N.
    replace (Datatypes.S (Datatypes.S k)+List.length (cmpValueCode c))%nat with (k+6)%nat by (cbn [cmpValueCode List.length]; lia).
    exact N.
Qed.
Print Assumptions reloadCmp_correct.
End AguaLCompilerCompare.
