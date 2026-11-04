(** Structural error closure for optimized leaves, all binary operators and
    Boolean-valued comparisons. Children may contain arbitrary array reads. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import AguaL AguaLTemps AguaLErrorFacts X64RegisterExit
  AguaLExprFacts AguaLGen AguaLGenFramedErrorContract AguaLGenErrorFrameCompose AguaLGenBinErrorFrames AguaLGenCompareErrorFrames.
Import ListNotations AguaLTemps AguaLErrorFacts X64RegisterExit AguaLExprFacts AguaLGen
  AguaLGenFramedErrorContract AguaLGenErrorFrameCompose AguaLGenBinErrorFrames AguaLGenCompareErrorFrames.
Set Implicit Arguments.
Module AguaLGenScalarErrorFrames.
Theorem gen_leaf_error c w l e : isSimple e=true -> FramedErrorCorrect c w l e.
Proof. intros Simple dst fr d code err G E P L A; exfalso; eapply simple_no_error; eauto. Qed.
Theorem gen_binary_error c w l op a b : FramedErrorCorrect c w l a -> FramedErrorCorrect c w l b ->
  FramedErrorCorrect c w l (AguaL.Binary op a b).
Proof.
  intros IHA IHB dst fr d code err G E P [LA LB] A.
  eapply genBin_error; [exact IHA|exact IHB|eapply binary_fails; exact E|exact G|exact P|exact LA|exact LB|exact A].
Qed.
Theorem gen_compare_error c w l op a b : FramedErrorCorrect c w l a -> FramedErrorCorrect c w l b ->
  FramedErrorCorrect c w l (AguaL.CmpW op a b).
Proof.
  intros IHA IHB dst fr d code err G E P [LA LB] A; destruct fr as [|tmp rest]; [discriminate|].
  cbn [gen] in G; destruct (genCmp (core c) op a b (gen c a) (gen c b) (dst::tmp::rest)) as [[cc prefix]|] eqn:C; [|discriminate].
  cbn [option_map] in G; inversion G; subst code; apply reg_exits_suffix.
  eapply genCmp_error; [exact IHA|exact IHB|eapply compare_fails; exact E|exact C|exact P|exact LA|exact LB|exact A].
Qed.
Print Assumptions gen_compare_error.
End AguaLGenScalarErrorFrames.
