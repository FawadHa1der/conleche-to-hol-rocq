(** The optimized generator's computed-tier prefix and removal of the tier
    scratch register from the index computation's available pool. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64Words X64 X64Hoare X64RegFrame AguaL AguaLCompileExpr
  AguaLTier AguaLExprFacts AguaLGen AguaLGenObserve AguaLGenContract AguaLGenTierLength.
Import ListNotations X64Words X64 X64Hoare X64RegFrame AguaLCompileExpr
  AguaLTier AguaLExprFacts AguaLGen AguaLGenObserve AguaLGenContract AguaLGenTierLength.
Set Implicit Arguments.
Module AguaLGenTierPrefix.
Lemma drop_pool_subset dst temp fr : forall r,allowed dst fr r -> allowed dst (temp::fr) r.
Proof. unfold allowed; cbn [In]; tauto. Qed.
Lemma tier_pool_subset dst temp fr : forall r,allowed temp fr r -> allowed dst (temp::fr) r.
Proof. unfold allowed; cbn [In]; tauto. Qed.
Lemma drop_pool_distinct (dst : reg) temp fr : NoDup (dst::temp::fr) -> NoDup (dst::fr).
Proof. intro ND; inversion ND as [|? ? D ND']; subst; inversion ND' as [|? ? T ND'']; subst; constructor; [intro H; apply D; now right|exact ND'']. Qed.
Lemma drop_pool_free dst temp fr : NoDup (dst::temp::fr) -> ~allowed dst fr temp.
Proof.
  intro ND; inversion ND as [|? ? D ND']; subst; inversion ND' as [|? ? T ND'']; subst.
  unfold allowed; intros [E|E]; [apply D; left; symmetry; exact E|apply T,E].
Qed.
Theorem pre_drop_scratch c w l d t e dst temp fr : Pre c w l d e dst (temp::fr) ->
  RegFrame (allowed dst (temp::fr)) d t -> Pre c w l t e dst fr.
Proof.
  intros P F; eapply pre_child; [exact P|eapply drop_pool_distinct; exact (pre_distinct P)|apply drop_pool_subset|
    exact (pre_source P)|exact (pre_registers P)|exact F].
Qed.
Theorem computed_tier_correct c w l e tier dst temp fr d u value ct tail :
  Correct c w l tier -> AguaL.evalE tier l=AguaL.Ok u -> gen c tier temp fr=Some ct ->
  Pre c w l d e dst (temp::fr) -> Facts (core c) w l d tier ->
  RegSafe (core c) tier (allowed dst (temp::fr)) ->
  (forall dm,RegFrame (allowed dst (temp::fr)) d dm -> regs dm temp=tierBit u ->
    Triple tail (fun t=>t=dm) (fun t=>RegValue (allowed dst fr) dm t dst value)) ->
  Triple (ct++tierDesc temp++tail) (fun t=>t=d)
    (fun t=>RegValue (allowed dst (temp::fr)) d t dst value).
Proof.
  intros IH E G P FT ST Tail.
  assert (PT : Pre c w l d tier temp fr).
  { eapply pre_child; [exact P|exact (proj2 (proj1 (NoDup_cons_iff _ _) (pre_distinct P)))|apply tier_pool_subset|
      exact FT|exact ST|apply rf_refl]. }
  pose proof (IH temp fr d u ct G E PT) as T.
  eapply triple_bind; [exact T|]; intros dt VT.
  eapply triple_bind with (a:=tierDesc temp); [apply tier_mask_correct|]; intros dm VM.
  assert (Root : RegFrame (allowed dst (temp::fr)) d dm).
  { eapply frame_continue; [|exact (rv_frame VM)|].
    - eapply rf_weaken; [apply tier_pool_subset|exact (rv_frame VT)].
    - unfold oneReg,allowed; intros r Eq; subst r; right; now left. }
  assert (Mask : regs dm temp=tierBit u) by (rewrite (rv_value VM),(rv_value VT); reflexivity).
  eapply triple_weaken; [intros t Same; exact Same| |apply Tail; [exact Root|exact Mask]].
  intros out V; constructor; [eapply frame_continue; [exact Root|exact (rv_frame V)|apply drop_pool_subset]|exact (rv_value V)].
Qed.
Lemma cached_pool_free c w l d e dst fr tier : Pre c w l d e dst fr ->
  isT (core c) tier=true -> ~allowed dst fr RSI.
Proof.
  intros P T; destruct tier; cbn [isT] in T; try discriminate.
  destruct (tierLocal (core c)) as [x|] eqn:X; [exact (pre_tier_reg P X)|discriminate].
Qed.
Print Assumptions computed_tier_correct.
End AguaLGenTierPrefix.
