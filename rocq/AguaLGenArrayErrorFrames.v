(** Source-level bounds errors for actual optimized array reads. The omission
    contradiction uses safeIdx_sound through the computed analysis context. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words X64 X64RegisterExit AguaL AguaLErrorFacts AguaLHeapView AguaLExprFacts
  AguaLGen AguaLGenContract AguaLGenArray AguaLGenFramedErrorContract AguaLGenAnalysisRules AguaLGenLoadErrorFrames AguaLGenTableErrorFrames.
Import X64Words X64 X64RegisterExit AguaLErrorFacts AguaLHeapView AguaLExprFacts
  AguaLGen AguaLGenContract AguaLGenArray AguaLGenFramedErrorContract AguaLGenAnalysisRules AguaLGenLoadErrorFrames AguaLGenTableErrorFrames.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLGenArrayErrorFrames.
Theorem gen_byte_error c w l a i : FramedErrorCorrect c w l i -> FramedErrorCorrect c w l (AguaL.Ld8 a i).
Proof.
  intros IH dst fr d code err G E P L Analysis; destruct (pre_source P) as [FI Array].
  eapply genLd_error with (isByte:=true) (mn:=0%nat) (ck:=checkByte c a i);
    [exact IH|exact P|exact L|exact Analysis|exact FI|exact (pre_registers P)|apply slot_table_free; exact (pre_table_reg P)|
     exact (byteLengthReads Array)|pose proof (byteLengthFits Array); lia|lia| | |exact G].
  - intros j EI; cbn [AguaL.evalE] in E; rewrite EI in E; eapply byte_error; exact E.
  - intros j EI Check; eapply analysis_byte; [exact Analysis|exact Check|exact EI].
Qed.
Theorem gen_word_error c w l a i : FramedErrorCorrect c w l i -> FramedErrorCorrect c w l (AguaL.Ld64 a i).
Proof.
  intros IH dst fr d code err G E P L Analysis; destruct (pre_source P) as [FI Array].
  assert (Fit : 0<=Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tier0 a)))<wordModulus)
    by (pose proof (wordLengthFits Array); unfold wordModulus in *; lia).
  pose proof (analysis_minimum Analysis (AguaL.tier0 a)) as Min.
  assert (Fail : forall j,AguaL.evalE i l=AguaL.Ok j -> Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tier0 a)))<=U j).
  { intros j EI; cbn [AguaL.evalE] in E; rewrite EI in E; eapply word_error; exact E. }
  assert (Skip : forall j,AguaL.evalE i l=AguaL.Ok j -> checkWord c (AguaL.tier0 a) i (minimumWords c (AguaL.tier0 a))=false ->
    U j<Z.of_nat (List.length (AguaL.words (AguaL.heap l) (AguaL.tier0 a)))).
  { intros j EI Check; eapply analysis_word; [exact Analysis|exact Min|exact Check|exact EI]. }
  cbn [gen] in G; destruct (tableWords c (AguaL.tier0 a)) as [off|].
  - eapply genLdT_error with (mn:=minimumWords c (AguaL.tier0 a)) (ck:=checkWord c (AguaL.tier0 a) i (minimumWords c (AguaL.tier0 a)));
      [exact IH|exact P|exact L|exact Analysis|exact FI|exact (pre_registers P)|apply slot_table_free; exact (pre_table_reg P)|
       exact (wordLengthReads Array)|exact Fit|exact Min|exact Fail|exact Skip|exact G].
  - eapply genLd_error with (isByte:=false) (mn:=minimumWords c (AguaL.tier0 a)) (ck:=checkWord c (AguaL.tier0 a) i (minimumWords c (AguaL.tier0 a)));
      [exact IH|exact P|exact L|exact Analysis|exact FI|exact (pre_registers P)|apply slot_table_free; exact (pre_table_reg P)|
       exact (wordLengthReads Array)|exact Fit|exact Min|exact Fail|exact Skip|exact G].
Qed.
Print Assumptions gen_word_error.
End AguaLGenArrayErrorFrames.
