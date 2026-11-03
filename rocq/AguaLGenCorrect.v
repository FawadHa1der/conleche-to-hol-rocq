(** Structural successful-evaluation refinement for every constructor of
    the pinned optimized generator. It covers every Some-code result; gen's
    explicit None for eight-byte block reads uses compileE's proved fallback.
    Source errors, command compilation and checker/artifact linkage are
    separate outstanding obligations. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64Words X64 X64Hoare X64RegFrame AguaL AguaLCompileExpr
  AguaLExprFacts AguaLGen AguaLGenContract AguaLGenBin AguaLGenCompare AguaLGenScalar
  AguaLGenArray AguaLGenRom AguaLGenTierLength AguaLGenTierWord AguaLGenTierHalf AguaLGenTierPacked.
Import ListNotations X64Words X64 X64Hoare X64RegFrame AguaLCompileExpr
  AguaLExprFacts AguaLGen AguaLGenContract AguaLGenBin AguaLGenCompare AguaLGenScalar
  AguaLGenArray AguaLGenRom AguaLGenTierLength AguaLGenTierWord AguaLGenTierHalf AguaLGenTierPacked.
Set Implicit Arguments.
Module AguaLGenCorrect.
Theorem gen_binary_correct c w l op a b : Correct c w l a -> Correct c w l b -> Correct c w l (AguaL.Binary op a b).
Proof.
  intros IHA IHB dst fr d value code G E P; cbn [AguaL.evalE] in E.
    destruct (AguaL.evalE a l) as [va|err] eqn:EA; [|discriminate].
    destruct (AguaL.evalE b l) as [vb|err] eqn:EB; [|discriminate].
    cbn [AguaL.bind] in E; inversion E; subst value.
    eapply genBin_correct; [exact IHA|exact IHB|exact EA|exact EB|exact G|exact P].

Qed.
Theorem gen_compare_correct c w l op a b : Correct c w l a -> Correct c w l b -> Correct c w l (AguaL.CmpW op a b).
Proof.
  intros IHA IHB dst fr d value code G E P; cbn [AguaL.evalE] in E.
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
Theorem gen_correct c w l e : Layouts (core c) e -> Correct c w l e.
Proof.
  induction e; cbn [Layouts]; intro L.
  - apply gen_leaf_correct; reflexivity.
  - apply gen_leaf_correct; reflexivity.
  - destruct L as [LA LB]; apply gen_binary_correct; [apply IHe1,LA|apply IHe2,LB].
  - apply gen_byte_correct,IHe,L.
  - apply gen_word_correct,IHe,L.
  - apply gen_leaf_correct; reflexivity.
  - apply gen_leaf_correct; reflexivity.
  - destruct L as [LA LB]; apply gen_compare_correct; [apply IHe1,LA|apply IHe2,LB].
  - apply gen_rom_correct,IHe,L.
  - apply gen_leaf_correct; reflexivity.
  - destruct L as [LT [LI Layout]]; apply gen_tier_word_correct; [exact Layout|apply IHe1,LT|apply IHe2,LI].
  - destruct L as [LT Layout]; apply gen_tier_length_correct; [exact Layout|apply IHe,LT].
  - intros dst fr d value code G; discriminate.
  - destruct L as [LT [LI Layout]]; apply gen_packed_correct; [exact Layout|apply IHe1,LT|apply IHe2,LI].
  - destruct L as [LT [LI Layout]]; apply gen_tier_half_correct; [exact Layout|apply IHe1,LT|apply IHe2,LI].
Qed.
Print Assumptions gen_correct.
End AguaLGenCorrect.
