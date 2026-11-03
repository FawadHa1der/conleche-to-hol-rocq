(** Every actual genBin selector, including immediate shifts, multiplication
    strength reduction and high-half multiplication's register allocation. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64Hoare X64CompilerBin X64RegFrame
  AguaL AguaLCompileExpr AguaLCompilerShift AguaLExprFacts AguaLGenPrimitive AguaLGen
  AguaLGenObserve AguaLGenContract AguaLGenAlu AguaLGenMulhi.
Import ListNotations X64Words X64 X64Parse X64Hoare X64CompilerBin X64RegFrame
  AguaLCompileExpr AguaLCompilerShift AguaLExprFacts AguaLGenPrimitive AguaLGen
  AguaLGenObserve AguaLGenContract AguaLGenAlu AguaLGenMulhi.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLGenBin.
Lemma generated_shift c w l op a b dst fr d va vb ca left count :
  Correct c w l a -> AguaL.evalE a l=AguaL.Ok va -> gen c a dst fr=Some ca ->
  Pre c w l d (AguaL.Binary op a b) dst fr ->
  shifted left va count=evalBin op va vb ->
  Triple (ca++[Instruction (shiftTo left dst count)]) (fun t=>t=d)
    (fun t=>RegValue (allowed dst fr) d t dst (evalBin op va vb)).
Proof.
  intros IH E G P Value.
  destruct (pre_source P) as [F _]; destruct (pre_registers P) as [S _].
  pose proof (IH dst fr d va ca G E (pre_initial_child a P F S)) as A.
  eapply triple_bind; [exact A|]; intros da V.
  eapply triple_weaken; [intros t Same; exact Same| |apply shiftTo_correct].
  intros out R; constructor.
  - eapply frame_continue; [exact (rv_frame V)|exact (rv_frame R)|apply one_allowed].
  - rewrite <-Value,<-(rv_value V); exact (rv_value R).
Qed.
Theorem genBin_correct c w l op a b : Correct c w l a -> Correct c w l b ->
  forall dst fr d va vb code,
  AguaL.evalE a l=AguaL.Ok va -> AguaL.evalE b l=AguaL.Ok vb ->
  genBin (core c) op a b (gen c a) (gen c b) dst fr=Some code ->
  Pre c w l d (AguaL.Binary op a b) dst fr ->
  Triple code (fun t=>t=d) (fun t=>RegValue (allowed dst fr) d t dst (evalBin op va vb)).
Proof.
  intros IHA IHB dst fr d va vb code EA EB Code P; destruct op;
    try (eapply genAlu_correct; [exact IHA|exact IHB|exact EA|exact EB|exact Code|exact P]).
  - destruct b; try (eapply genAlu_correct; [exact IHA|exact IHB|exact EA|exact EB|exact Code|exact P]).
    cbn [genBin] in Code; destruct (U w0 =? 2^Z.log2 (U w0)) eqn:Power.
    + destruct (gen c a dst fr) as [ca|] eqn:GA; [|discriminate]. cbn [option_map] in Code; inversion Code; subst code.
      cbn [AguaL.evalE] in EB; inversion EB; subst vb.
      eapply generated_shift; [exact IHA|exact EA|exact GA|exact P|apply strength_reduce; apply Z.eqb_eq,Power].
    + eapply genAlu_correct; [exact IHA|exact IHB|exact EA|exact EB|exact Code|exact P].
  - destruct b; try discriminate; cbn [genBin] in Code.
    destruct (gen c a dst fr) as [ca|] eqn:GA; [|discriminate]. cbn [option_map] in Code; inversion Code; subst code.
    cbn [AguaL.evalE] in EB; inversion EB; subst vb.
    eapply generated_shift; [exact IHA|exact EA|exact GA|exact P|rewrite shifted_mod; reflexivity].
  - destruct b; try discriminate; cbn [genBin] in Code.
    destruct (gen c a dst fr) as [ca|] eqn:GA; [|discriminate]. cbn [option_map] in Code; inversion Code; subst code.
    cbn [AguaL.evalE] in EB; inversion EB; subst vb.
    eapply generated_shift; [exact IHA|exact EA|exact GA|exact P|rewrite shifted_mod; reflexivity].
  - eapply genMulhi_correct; [exact IHA|exact IHB|exact EA|exact EB|exact Code|exact P].
Qed.
Print Assumptions genBin_correct.
End AguaLGenBin.
