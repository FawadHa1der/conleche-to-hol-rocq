(** Every optimized binary lowering preserves source bounds failures. Constant
    shifts and power-of-two multiplication execute only their nonconstant child. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words X64 X64Parse X64CompilerBin X64RegisterExit
  AguaL AguaLExprFacts AguaLGenPrimitive AguaLGen AguaLGenContract
  AguaLGenFramedErrorContract AguaLGenErrorFrameCompose AguaLGenAluErrorFrames AguaLGenMulhiErrorFrames.
Import ListNotations X64Words X64 X64Parse X64CompilerBin X64RegisterExit AguaLExprFacts
  AguaLGenPrimitive AguaLGen AguaLGenContract AguaLGenFramedErrorContract AguaLGenErrorFrameCompose
  AguaLGenAluErrorFrames AguaLGenMulhiErrorFrames.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLGenBinErrorFrames.
Lemma generated_constant_error c w l op a b dst fr d ca suffix :
  FramedErrorCorrect c w l a -> (Fails a l \/ Fails (AguaL.Const b) l) -> gen c a dst fr=Some ca ->
  Pre c w l d (AguaL.Binary op a (AguaL.Const b)) dst fr -> Layouts (core c) a -> Analysis c l ->
  RegExits (ca++suffix) "ca_error"%string (allowed dst fr) d.
Proof.
  intros IH Fail G P L A; assert (F : Fails a l).
  { destruct Fail as [H|[err E]]; [exact H|discriminate]. }
  eapply generated_error_suffix; [exact IH|exact F|exact G|exact P|exact (proj1 (pre_source P))|
    exact (proj1 (pre_registers P))|exact L|exact A].
Qed.
Theorem genBin_error c w l op a b : FramedErrorCorrect c w l a -> FramedErrorCorrect c w l b ->
  forall dst fr d code,(Fails a l \/ Fails b l) ->
  genBin (core c) op a b (gen c a) (gen c b) dst fr=Some code ->
  Pre c w l d (AguaL.Binary op a b) dst fr -> Layouts (core c) a -> Layouts (core c) b -> Analysis c l ->
  RegExits code "ca_error"%string (allowed dst fr) d.
Proof.
  intros IHA IHB dst fr d code Fail Code P LA LB A; destruct op;
    try (eapply genAlu_error; [exact IHA|exact IHB|exact Fail|exact Code|exact P|exact LA|exact LB|exact A]).
  - destruct b; try (eapply genAlu_error; [exact IHA|exact IHB|exact Fail|exact Code|exact P|exact LA|exact LB|exact A]).
    cbn [genBin] in Code; destruct (U w0 =? 2^Z.log2 (U w0)).
    + destruct (gen c a dst fr) as [ca|] eqn:GA; [|discriminate]. cbn [option_map] in Code; inversion Code; subst code.
      eapply generated_constant_error; [exact IHA|exact Fail|exact GA|exact P|exact LA|exact A].
    + eapply genAlu_error; [exact IHA|exact IHB|exact Fail|exact Code|exact P|exact LA|exact LB|exact A].
  - destruct b; try discriminate; cbn [genBin] in Code.
    destruct (gen c a dst fr) as [ca|] eqn:GA; [|discriminate]. cbn [option_map] in Code; inversion Code; subst code.
    eapply generated_constant_error; [exact IHA|exact Fail|exact GA|exact P|exact LA|exact A].
  - destruct b; try discriminate; cbn [genBin] in Code.
    destruct (gen c a dst fr) as [ca|] eqn:GA; [|discriminate]. cbn [option_map] in Code; inversion Code; subst code.
    eapply generated_constant_error; [exact IHA|exact Fail|exact GA|exact P|exact LA|exact A].
  - eapply genMulhi_error; [exact IHA|exact IHB|exact Fail|exact Code|exact P|exact LA|exact LB|exact A].
Qed.
Print Assumptions genBin_error.
End AguaLGenBinErrorFrames.
