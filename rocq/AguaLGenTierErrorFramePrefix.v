(** Computed-tier prefixes either propagate their source error, or mask the
    actual temporary register and continue with a smaller disjoint index pool. *)
From Stdlib Require Import Lists.List Strings.String.
From ConLeche Require Import X64Words X64 X64RegFrame X64RegisterExit AguaL AguaLErrorFacts
  AguaLCompileExpr AguaLTier AguaLTierIndex AguaLExprFacts AguaLGen AguaLGenObserve AguaLGenContract
  AguaLGenCorrect AguaLGenTierLength AguaLGenTierPrefix AguaLGenFramedErrorContract.
Import ListNotations X64Words X64 X64RegFrame X64RegisterExit AguaLErrorFacts
  AguaLCompileExpr AguaLTier AguaLTierIndex AguaLExprFacts AguaLGen AguaLGenObserve AguaLGenContract
  AguaLGenCorrect AguaLGenTierLength AguaLGenTierPrefix AguaLGenFramedErrorContract.
Set Implicit Arguments.
Module AguaLGenTierErrorFramePrefix.
Theorem computed_tier_exits c w l root tier dst temp fr d ct tail :
  FramedErrorCorrect c w l tier -> gen c tier temp fr=Some ct ->
  Pre c w l d root dst (temp::fr) -> Facts (core c) w l d tier ->
  RegSafe (core c) tier (allowed dst (temp::fr)) -> Layouts (core c) tier -> Analysis c l ->
  (forall u dm,AguaL.evalE tier l=AguaL.Ok u -> RegFrame (allowed dst (temp::fr)) d dm -> regs dm temp=tierBit u ->
    RegExits tail "ca_error"%string (allowed dst fr) dm) ->
  RegExits (ct++tierDesc temp++tail) "ca_error"%string (allowed dst (temp::fr)) d.
Proof.
  intros IH G P FT ST LT Analysis Tail.
  assert (PT : Pre c w l d tier temp fr).
  { eapply pre_child; [exact P|exact (proj2 (proj1 (NoDup_cons_iff _ _) (pre_distinct P)))|apply tier_pool_subset|
      exact FT|exact ST|apply rf_refl]. }
  destruct (AguaL.evalE tier l) as [u|err] eqn:ET.
  - eapply reg_exits_prefix; [exact (@gen_correct c w l tier LT temp fr d u ct G ET PT)|].
    intros dt VT; split; [eapply rf_weaken; [apply tier_pool_subset|exact (rv_frame VT)]|]. eapply reg_exits_prefix with (code:=tierDesc temp); [apply tier_mask_correct|].
    intros dm VM; assert (Root : RegFrame (allowed dst (temp::fr)) d dm).
    { eapply frame_continue; [|exact (rv_frame VM)|].
      - eapply rf_weaken; [apply tier_pool_subset|exact (rv_frame VT)].
      - unfold oneReg,allowed; intros r Eq; subst r; right; now left. }
    split.
    + eapply rf_weaken; [|exact (rv_frame VM)]. unfold oneReg,allowed; intros r Eq; subst r; right; now left.
    + eapply reg_exits_weaken with (A:=allowed dst fr).
      * unfold allowed; intros r [Eq|Member]; [left; exact Eq|right; right; exact Member].
      * eapply Tail; [reflexivity|exact Root|rewrite (rv_value VM),(rv_value VT); reflexivity].
  - apply reg_exits_suffix; eapply reg_exits_weaken; [apply tier_pool_subset|]. eapply IH; [exact G|exact ET|exact PT|exact LT|exact Analysis].
Qed.
Theorem gen_tier_length_error c w l a tier : FramedErrorCorrect c w l tier -> FramedErrorCorrect c w l (AguaL.Len64T a tier).
Proof.
  intros IH dst fr d code err G E P [LT Layout] Analysis.
  cbn [AguaL.evalE] in E; destruct (AguaL.evalE tier l) as [u|error] eqn:ET; [discriminate|].
  cbn [gen] in G; destruct (isT (core c) tier) eqn:Cached.
  - exfalso; eapply simple_no_error; [eapply isT_simple; exact Cached|exact ET].
  - destruct (gen c tier dst fr) as [ct|] eqn:GT; [|discriminate]; cbn [option_map] in G; inversion G; subst code.
    apply reg_exits_suffix; eapply IH; [exact GT|exact ET| |exact LT|exact Analysis].
    eapply pre_initial_child; [exact P|exact (proj1 (pre_source P))|exact (pre_registers P)].
Qed.
Print Assumptions computed_tier_exits.
End AguaLGenTierErrorFramePrefix.
