(** The actual stored Nat rule RHSs and their semantic application laws.
    These are prerequisites for constructor-directed iota, not delta aliases. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Omega NatModel Syntax
  Denotes Semantics BasisSyntax BuiltinInterpretation Kernel Frontend KernelMonotone SpineModel NatInstall PlainRule.
Import ListNotations.
Set Implicit Arguments.
Module NatIota.
Module B := BasisSyntax.
Module N := NatValues.
Definition zeroRhs := match B.natRecRaw with CIRec _ _ _ (r::_) => rr_rhs r | _ => EBVar 0 end.
Definition succRhs := match B.natRecRaw with CIRec _ _ _ (_::r::_) => rr_rhs r | _ => EBVar 0 end.
Definition sourceEnv := B.natInstalledEnv Env_empty.
Lemma zero_rhs_checked : exists T, inferType 150 sourceEnv [] zeroRhs = Some T.
Proof. eexists; vm_compute; reflexivity. Qed.
Lemma succ_rhs_checked : exists T, inferType 200 sourceEnv [] succRhs = Some T.
Proof. eexists; vm_compute; reflexivity. Qed.
Section Laws.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Variable (env : Env) (m : EnvModel env).
Hypothesis find_nat : Env_find env natName = Some B.natRaw.
Hypothesis find_zero : Env_find env natZeroName = Some B.natZeroRaw.
Hypothesis find_succ : Env_find env natSuccName = Some B.natSuccRaw.
Hypothesis find_rec : Env_find env natRecName = Some B.natRecRaw.
Hypothesis val_nat : forall psi, em_cval m natName psi = Ordinals.omega C M.
Hypothesis val_zero : forall psi, em_cval m natZeroName psi = P.empty C M.
Hypothesis val_succ : forall psi, em_cval m natSuccName psi = @N.natSuccV V C M H.
Hypothesis val_rec : forall psi, em_cval m natRecName psi = @N.natRecV V C M H (psi uParamName).
Definition zeroTower u := lamV (@N.natMotiveSpace V C M H u) (fun motive =>
  lamV (app motive (P.empty C M)) (fun z => lamV (@N.natStepSpace V C M H motive) (fun _ => z))).
Definition succTower u := lamV (@N.natMotiveSpace V C M H u) (fun motive =>
  lamV (app motive (P.empty C M)) (fun z => lamV (@N.natStepSpace V C M H motive) (fun s =>
    lamV (Ordinals.omega C M) (fun n => app (app s n)
      (app (app (app (app (@N.natRecV V C M H u) motive) z) s) n))))).
Lemma zero_rhs_interp : forall phi rho,
  interp (em_cval m) env phi rho zeroRhs = zeroTower (phi uParamName).
Proof.
  intros phi rho.
  change (lamV (interp (em_cval m) env phi rho B.natRecMotive)
    (fun motive => lamV (app motive (interp (em_cval m) env phi rho (EConst natZeroName [])))
      (fun z => lamV (interp (em_cval m) env phi (push z (push motive rho)) B.natRecSucc)
        (fun _ => z))) = zeroTower (phi uParamName)).
  unfold zeroTower.
  rewrite (@BuiltinInterpretation.natRecMotive_interp V C M H env (em_cval m) find_nat val_nat).
  apply (@lamV_congr V ST); intros motive hm.
  assert (hzval : interp (em_cval m) env phi rho (EConst natZeroName []) = P.empty C M).
  { cbn [interp]; rewrite find_zero; apply val_zero. }
  rewrite hzval.
  apply (@lamV_congr V ST); intros z hz.
  rewrite (@BuiltinInterpretation.natRecSucc_interp V C M H env (em_cval m) find_nat find_succ val_nat val_succ).
  reflexivity.
Qed.
Lemma succ_rhs_interp : forall phi rho,
  interp (em_cval m) env phi rho succRhs = succTower (phi uParamName).
Proof.
  intros phi rho.
  change (lamV (interp (em_cval m) env phi rho B.natRecMotive)
    (fun motive => lamV (app motive (interp (em_cval m) env phi rho (EConst natZeroName [])))
      (fun z => lamV (interp (em_cval m) env phi (push z (push motive rho)) B.natRecSucc)
        (fun s => lamV (interp (em_cval m) env phi rho B.natT)
          (fun n => app (app s n) (app (app (app (app
            (interp (em_cval m) env phi rho (EConst natRecName [B.u])) motive) z) s) n))))) = succTower (phi uParamName)).
  unfold succTower.
  rewrite (@BuiltinInterpretation.natRecMotive_interp V C M H env (em_cval m) find_nat val_nat).
  apply (@lamV_congr V ST); intros motive hm.
  assert (hzval : interp (em_cval m) env phi rho (EConst natZeroName []) = P.empty C M).
  { cbn [interp]; rewrite find_zero; apply val_zero. }
  rewrite hzval.
  apply (@lamV_congr V ST); intros z hz.
  rewrite (@BuiltinInterpretation.natRecSucc_interp V C M H env (em_cval m) find_nat find_succ val_nat val_succ).
  apply (@lamV_congr V ST); intros s hs.
  rewrite (@BuiltinInterpretation.natT_interp V C M H env (em_cval m) find_nat val_nat).
  apply (@lamV_congr V ST); intros n hn.
  cbn [interp]; rewrite find_rec, val_rec; reflexivity.
Qed.
Lemma rhs_wellDenoted : forall rhs,
  rhs = zeroRhs \/ rhs = succRhs -> forall phi rho, WellDenoted (em_cval m) env phi rho rhs.
Proof.
  intros rhs hr phi rho.
  assert (hi : EnvIncludes sourceEnv env).
  { apply EnvIncludes_of_members; intros ci [<-|[<-|[<-|[<-|hc]]]];
      [exact find_rec|exact find_succ|exact find_zero|exact find_nat|contradiction]. }
  destruct hr as [he | he]; subst rhs.
  - destruct zero_rhs_checked as [T ht].
    pose proof (infer_env_mono sourceEnv env hi [] zeroRhs T (inferType_sound 150 sourceEnv [] zeroRhs T ht)) as h.
    exact (proj1 (infer_sound env m phi [] zeroRhs T h rho I)).
  - destruct succ_rhs_checked as [T ht].
    pose proof (infer_env_mono sourceEnv env hi [] succRhs T (inferType_sound 200 sourceEnv [] succRhs T ht)) as h.
    exact (proj1 (infer_sound env m phi [] succRhs T h rho I)).
Qed.
Lemma natRec_spine_domains : forall u motive z s n,
  SpineModel.Slots (@N.natRecV V C M H u) [motive;z;s;n] ->
  SpineModel.apps (@N.natRecV V C M H u) [motive;z;s;n] <> pt ->
  motive ∈ˢ @N.natMotiveSpace V C M H u /\ z ∈ˢ app motive (P.empty C M) /\
  s ∈ˢ @N.natStepSpace V C M H motive /\ n ∈ˢ Ordinals.omega C M.
Proof.
  intros u motive z s n hs hn.
  pose proof (@N.natRecV_mem V C M H u) as hf.
  unfold N.natRecType in hf.
  destruct (@SpineModel.slots_typed_cons V ST _ _ _ _ _ hs hn hf) as [hm [hs1 [hf1 hn1]]].
  destruct (@SpineModel.slots_typed_cons V ST _ _ _ _ _ hs1 hn1 hf1) as [hz [hs2 [hf2 hn2]]].
  destruct (@SpineModel.slots_typed_cons V ST _ _ _ _ _ hs2 hn2 hf2) as [hs' [hs3 [hf3 hn3]]].
  destruct (@SpineModel.slots_typed_cons V ST _ _ _ _ _ hs3 hn3 hf3) as [hn' _].
  auto.
Qed.
Lemma zero_rule_equation : forall u motive z s,
  motive ∈ˢ @N.natMotiveSpace V C M H u -> z ∈ˢ app motive (P.empty C M) ->
  s ∈ˢ @N.natStepSpace V C M H motive ->
  app (app (app (app (@N.natRecV V C M H u) motive) z) s) (P.empty C M) =
    app (app (app (zeroTower u) motive) z) s.
Proof.
  intros u motive z s hm hz hs; unfold zeroTower.
  rewrite (@app_lamV V ST _ _ _ hm), (@app_lamV V ST _ _ _ hz), (@app_lamV V ST _ _ _ hs).
  apply N.natRecV_zero; assumption.
Qed.
Lemma succ_rule_equation : forall u motive z s n,
  motive ∈ˢ @N.natMotiveSpace V C M H u -> z ∈ˢ app motive (P.empty C M) ->
  s ∈ˢ @N.natStepSpace V C M H motive -> n ∈ˢ Ordinals.omega C M ->
  app (app (app (app (@N.natRecV V C M H u) motive) z) s) (app (@N.natSuccV V C M H) n) =
    app (app (app (app (succTower u) motive) z) s) n.
Proof.
  intros u motive z s n hm hz hs hn; unfold succTower.
  rewrite (@app_lamV V ST _ _ _ hm), (@app_lamV V ST _ _ _ hz),
    (@app_lamV V ST _ _ _ hs), (@app_lamV V ST _ _ _ hn).
  apply N.natRecV_succ; assumption.
Qed.
Lemma nat_redex_domains : forall phi rho l motive z s major,
  WellDenoted (em_cval m) env phi rho (mkAppN (EConst natRecName [l]) [motive;z;s;major]) ->
  interp (em_cval m) env phi rho (mkAppN (EConst natRecName [l]) [motive;z;s;major]) <> pt ->
  interp (em_cval m) env phi rho motive ∈ˢ @N.natMotiveSpace V C M H (Level_eval phi l) /\
  interp (em_cval m) env phi rho z ∈ˢ app (interp (em_cval m) env phi rho motive) (P.empty C M) /\
  interp (em_cval m) env phi rho s ∈ˢ @N.natStepSpace V C M H (interp (em_cval m) env phi rho motive) /\
  interp (em_cval m) env phi rho major ∈ˢ Ordinals.omega C M.
Proof.
  intros phi rho l motive z s major hw hn.
  assert (hrec : interp (em_cval m) env phi rho (EConst natRecName [l]) = @N.natRecV V C M H (Level_eval phi l)).
  { cbn [interp]; rewrite find_rec, val_rec; reflexivity. }
  destruct (@SpineModel.wellDenoted_spine_inv V ST (em_cval m) env phi
    [motive;z;s;major] (EConst natRecName [l]) rho hw) as [_ [_ hs]].
  rewrite hrec in hs; cbn [map] in hs.
  rewrite (@SpineModel.interp_apps V ST), hrec in hn; cbn [map] in hn.
  exact (@natRec_spine_domains (Level_eval phi l)
    (interp (em_cval m) env phi rho motive) (interp (em_cval m) env phi rho z)
    (interp (em_cval m) env phi rho s) (interp (em_cval m) env phi rho major) hs hn).
Qed.
Definition zeroTowerType u := piV (@N.natMotiveSpace V C M H u) (fun motive =>
  piV (app motive (P.empty C M)) (fun _ => piV (@N.natStepSpace V C M H motive)
    (fun _ => app motive (P.empty C M)))).
Lemma zeroTower_mem : forall u, zeroTower u ∈ˢ zeroTowerType u.
Proof.
  intro u; unfold zeroTower,zeroTowerType.
  apply (@lamV_mem V ST); [intros motive hm|intros; apply IsTy_piV].
  apply (@lamV_mem V ST); [intros z hz|intros; apply IsTy_piV].
  apply (@lamV_mem V ST); [intros; exact hz|intros].
  apply (@IsTy_of_mem_typeU V ST u).
  apply (@N.natMotive_apply V C M H); [exact hm|apply (Ordinals.empty_mem_omega M H)].
Qed.
Theorem zero_reduct_wellDenoted : forall phi rho l motive z s,
  WellDenoted (em_cval m) env phi rho
    (mkAppN (EConst natRecName [l]) [motive;z;s;EConst natZeroName []]) ->
  interp (em_cval m) env phi rho
    (mkAppN (EConst natRecName [l]) [motive;z;s;EConst natZeroName []]) <> pt ->
  WellDenoted (em_cval m) env phi rho (mkAppN (instL [uParamName] [l] zeroRhs) [motive;z;s]).
Proof.
  intros phi rho l motive z s hw hn.
  destruct (@nat_redex_domains phi rho l motive z s (EConst natZeroName []) hw hn) as [hm [hz [hs hmajor]]].
  destruct (@SpineModel.wellDenoted_spine_inv V ST (em_cval m) env phi
    [motive;z;s;EConst natZeroName []] (EConst natRecName [l]) rho hw) as [_ [hargs _]].
  inversion hargs as [|? ? hwm hargs1]; subst.
  inversion hargs1 as [|? ? hwz hargs2]; subst.
  inversion hargs2 as [|? ? hws hargs3]; subst.
  set (r := instL [uParamName] [l] zeroRhs).
  assert (hwr : WellDenoted (em_cval m) env phi rho r).
  { unfold r; rewrite (@WellDenoted_instL V ST (em_cval m) (@em_cval_congr V ST env m)).
    apply rhs_wellDenoted; left; reflexivity. }
  assert (hr : interp (em_cval m) env phi rho r ∈ˢ zeroTowerType (Level_eval phi l)).
  { unfold r; rewrite (@interp_instL V ST (em_cval m) (@em_cval_congr V ST env m)), zero_rhs_interp.
    apply zeroTower_mem. }
  unfold zeroTowerType in hr.
  pose proof (@app_mem_piV V ST _ _ _ _ hr hm) as hrm.
  pose proof (@app_mem_piV V ST _ _ _ _ hrm hz) as hrmz.
  assert (hwrm : WellDenoted (em_cval m) env phi rho (EApp r motive)).
  { eapply (@SpineModel.wellDenoted_app_typed V ST); [exact hwr|exact hwm|exact hr|exact hm|apply IsTy_piV]. }
  assert (hwrmz : WellDenoted (em_cval m) env phi rho (EApp (EApp r motive) z)).
  { eapply (@SpineModel.wellDenoted_app_typed V ST); [exact hwrm|exact hwz|exact hrm|exact hz|].
    apply (@IsTy_of_mem_typeU V ST (Level_eval phi l)).
    apply (@N.natMotive_apply V C M H); [exact hm|apply (Ordinals.empty_mem_omega M H)]. }
  change (WellDenoted (em_cval m) env phi rho (EApp (EApp (EApp r motive) z) s)).
  eapply (@SpineModel.wellDenoted_app_typed V ST); [exact hwrmz|exact hws|exact hrmz|exact hs|apply IsTy_piV].
Qed.
Theorem zero_redex_interp : forall phi rho l motive z s,
  WellDenoted (em_cval m) env phi rho
    (mkAppN (EConst natRecName [l]) [motive;z;s;EConst natZeroName []]) ->
  interp (em_cval m) env phi rho
    (mkAppN (EConst natRecName [l]) [motive;z;s;EConst natZeroName []]) <> pt ->
  interp (em_cval m) env phi rho
    (mkAppN (EConst natRecName [l]) [motive;z;s;EConst natZeroName []]) =
  interp (em_cval m) env phi rho (mkAppN (instL [uParamName] [l] zeroRhs) [motive;z;s]).
Proof.
  intros phi rho l motive z s hw hn.
  assert (hrec : interp (em_cval m) env phi rho (EConst natRecName [l]) = @N.natRecV V C M H (Level_eval phi l)).
  { cbn [interp]; rewrite find_rec, val_rec; reflexivity. }
  assert (hzval : interp (em_cval m) env phi rho (EConst natZeroName []) = P.empty C M).
  { cbn [interp]; rewrite find_zero; apply val_zero. }
  destruct (@SpineModel.wellDenoted_spine_inv V ST (em_cval m) env phi
    [motive;z;s;EConst natZeroName []] (EConst natRecName [l]) rho hw) as [_ [_ hs]].
  rewrite hrec in hs; cbn [map] in hs; rewrite hzval in hs.
  rewrite (@SpineModel.interp_apps V ST), hrec in hn; cbn [map] in hn; rewrite hzval in hn.
  destruct (@natRec_spine_domains (Level_eval phi l)
    (interp (em_cval m) env phi rho motive) (interp (em_cval m) env phi rho z)
    (interp (em_cval m) env phi rho s) (P.empty C M) hs hn) as [hm [hz [hst hzero]]].
  rewrite !(@SpineModel.interp_apps V ST), hrec.
  rewrite (@interp_instL V ST (em_cval m) (@em_cval_congr V ST env m)).
  rewrite zero_rhs_interp; cbn [map SpineModel.apps]; rewrite hzval.
  exact (@zero_rule_equation (Level_eval phi l)
    (interp (em_cval m) env phi rho motive) (interp (em_cval m) env phi rho z)
    (interp (em_cval m) env phi rho s) hm hz hst).
Qed.
Lemma natSucc_arg_domain : forall phi rho x,
  WellDenoted (em_cval m) env phi rho (EApp (EConst natSuccName []) x) ->
  interp (em_cval m) env phi rho (EApp (EConst natSuccName []) x) ∈ˢ Ordinals.omega C M ->
  interp (em_cval m) env phi rho x ∈ˢ Ordinals.omega C M.
Proof.
  intros phi rho x hw hmem.
  destruct hw as [hwf [hwx [p [A [D [hf [ha hp]]]]]]].
  cbn [interp] in hf,hmem; rewrite find_succ, val_succ in hf,hmem.
  assert (hne : @N.natSuccV V C M H <> pt).
  { intro he; rewrite he, app_pt in hmem; exact (@N.pt_not_mem_omega V C M H hmem). }
  eapply (@SpineModel.slot_domain V ST); [apply N.natSuccV_mem|exact hne|].
  exists p,A,D; auto.
Qed.
Definition succTowerType u := piV (@N.natMotiveSpace V C M H u) (fun motive =>
  piV (app motive (P.empty C M)) (fun _ => piV (@N.natStepSpace V C M H motive)
    (fun _ => piV (Ordinals.omega C M) (fun n => app motive (Ordinals.vsucc C n))))).
Lemma succTower_mem : forall u, succTower u ∈ˢ succTowerType u.
Proof.
  intro u; unfold succTower,succTowerType.
  apply (@lamV_mem V ST); [intros motive hm|intros; apply IsTy_piV].
  apply (@lamV_mem V ST); [intros z hz|intros; apply IsTy_piV].
  apply (@lamV_mem V ST); [intros s hs|intros; apply IsTy_piV].
  apply (@lamV_mem V ST).
  - intros n hn; apply (@N.natStep_apply V C M H); [exact hs|exact hn|].
    unfold ST in *.
    rewrite (@N.natRecV_app V C M H u motive z s n hm hz hs hn).
    apply (@N.natRecV_mem_fibre V C M H); assumption.
  - intros n hn; apply (@IsTy_of_mem_typeU V ST u).
    apply (@N.natMotive_apply V C M H); [exact hm|apply (Ordinals.vsucc_mem_omega M H); exact hn].
Qed.
Theorem succ_redex_interp : forall phi rho l motive z s n,
  WellDenoted (em_cval m) env phi rho
    (mkAppN (EConst natRecName [l]) [motive;z;s;EApp (EConst natSuccName []) n]) ->
  interp (em_cval m) env phi rho
    (mkAppN (EConst natRecName [l]) [motive;z;s;EApp (EConst natSuccName []) n]) <> pt ->
  interp (em_cval m) env phi rho
    (mkAppN (EConst natRecName [l]) [motive;z;s;EApp (EConst natSuccName []) n]) =
  interp (em_cval m) env phi rho (mkAppN (instL [uParamName] [l] succRhs) [motive;z;s;n]).
Proof.
  intros phi rho l motive z s n hw hn.
  destruct (@nat_redex_domains phi rho l motive z s (EApp (EConst natSuccName []) n) hw hn)
    as [hm [hz [hs hmajor]]].
  destruct (@SpineModel.wellDenoted_spine_inv V ST (em_cval m) env phi
    [motive;z;s;EApp (EConst natSuccName []) n] (EConst natRecName [l]) rho hw) as [_ [hargs _]].
  inversion hargs as [|? ? hwm hargs1]; subst.
  inversion hargs1 as [|? ? hwz hargs2]; subst.
  inversion hargs2 as [|? ? hws hargs3]; subst.
  inversion hargs3 as [|? ? hwmajor hargs4]; subst.
  pose proof (@natSucc_arg_domain phi rho n hwmajor hmajor) as hnat.
  assert (hrec : interp (em_cval m) env phi rho (EConst natRecName [l]) = @N.natRecV V C M H (Level_eval phi l)).
  { cbn [interp]; rewrite find_rec, val_rec; reflexivity. }
  rewrite !(@SpineModel.interp_apps V ST), hrec.
  rewrite (@interp_instL V ST (em_cval m) (@em_cval_congr V ST env m)), succ_rhs_interp.
  cbn [map SpineModel.apps]; cbn [interp]; rewrite find_succ, val_succ.
  exact (@succ_rule_equation (Level_eval phi l)
    (interp (em_cval m) env phi rho motive) (interp (em_cval m) env phi rho z)
    (interp (em_cval m) env phi rho s) (interp (em_cval m) env phi rho n) hm hz hs hnat).
Qed.
Theorem succ_reduct_wellDenoted : forall phi rho l motive z s n,
  WellDenoted (em_cval m) env phi rho
    (mkAppN (EConst natRecName [l]) [motive;z;s;EApp (EConst natSuccName []) n]) ->
  interp (em_cval m) env phi rho
    (mkAppN (EConst natRecName [l]) [motive;z;s;EApp (EConst natSuccName []) n]) <> pt ->
  WellDenoted (em_cval m) env phi rho (mkAppN (instL [uParamName] [l] succRhs) [motive;z;s;n]).
Proof.
  intros phi rho l motive z s n hw hn.
  destruct (@nat_redex_domains phi rho l motive z s (EApp (EConst natSuccName []) n) hw hn)
    as [hm [hz [hs hmajor]]].
  destruct (@SpineModel.wellDenoted_spine_inv V ST (em_cval m) env phi
    [motive;z;s;EApp (EConst natSuccName []) n] (EConst natRecName [l]) rho hw) as [_ [hargs _]].
  inversion hargs as [|? ? hwm hargs1]; subst.
  inversion hargs1 as [|? ? hwz hargs2]; subst.
  inversion hargs2 as [|? ? hws hargs3]; subst.
  inversion hargs3 as [|? ? hwmajor hargs4]; subst.
  pose proof (@natSucc_arg_domain phi rho n hwmajor hmajor) as hnat.
  destruct hwmajor as [_ [hwn _]].
  set (r := instL [uParamName] [l] succRhs).
  assert (hwr : WellDenoted (em_cval m) env phi rho r).
  { unfold r; rewrite (@WellDenoted_instL V ST (em_cval m) (@em_cval_congr V ST env m)).
    apply rhs_wellDenoted; right; reflexivity. }
  assert (hr : interp (em_cval m) env phi rho r ∈ˢ succTowerType (Level_eval phi l)).
  { unfold r; rewrite (@interp_instL V ST (em_cval m) (@em_cval_congr V ST env m)), succ_rhs_interp.
    apply succTower_mem. }
  unfold succTowerType in hr.
  pose proof (@app_mem_piV V ST _ _ _ _ hr hm) as hrm.
  pose proof (@app_mem_piV V ST _ _ _ _ hrm hz) as hrmz.
  pose proof (@app_mem_piV V ST _ _ _ _ hrmz hs) as hrmzs.
  assert (hwrm : WellDenoted (em_cval m) env phi rho (EApp r motive)).
  { eapply (@SpineModel.wellDenoted_app_typed V ST); [exact hwr|exact hwm|exact hr|exact hm|apply IsTy_piV]. }
  assert (hwrmz : WellDenoted (em_cval m) env phi rho (EApp (EApp r motive) z)).
  { eapply (@SpineModel.wellDenoted_app_typed V ST); [exact hwrm|exact hwz|exact hrm|exact hz|].
    apply (@IsTy_of_mem_typeU V ST (Level_eval phi l)).
    apply (@N.natMotive_apply V C M H); [exact hm|apply (Ordinals.empty_mem_omega M H)]. }
  assert (hwrmzs : WellDenoted (em_cval m) env phi rho (EApp (EApp (EApp r motive) z) s)).
  { eapply (@SpineModel.wellDenoted_app_typed V ST); [exact hwrmz|exact hws|exact hrmz|exact hs|apply IsTy_piV]. }
  change (WellDenoted (em_cval m) env phi rho (EApp (EApp (EApp (EApp r motive) z) s) n)).
  eapply (@SpineModel.wellDenoted_app_typed V ST); [exact hwrmzs|exact hwn|exact hrmzs|exact hnat|apply N.IsTy_omega].
Qed.
Theorem succ_red_sound : forall phi Gamma l motive z s n,
  RedSem m phi Gamma
    (mkAppN (EConst natRecName [l]) [motive;z;s;EApp (EConst natSuccName []) n])
    (mkAppN (instL [uParamName] [l] succRhs) [motive;z;s;n]).
Proof.
  intros phi Gamma l motive z s n rho hsat hw hn; split.
  - exact (@succ_reduct_wellDenoted phi rho l motive z s n hw hn).
  - exact (@succ_redex_interp phi rho l motive z s n hw hn).
Qed.
Theorem zero_red_sound : forall phi Gamma l motive z s,
  RedSem m phi Gamma
    (mkAppN (EConst natRecName [l]) [motive;z;s;EConst natZeroName []])
    (mkAppN (instL [uParamName] [l] zeroRhs) [motive;z;s]).
Proof.
  intros phi Gamma l motive z s rho hsat hw hn; split.
  - exact (@zero_reduct_wellDenoted phi rho l motive z s hw hn).
  - exact (@zero_redex_interp phi rho l motive z s hw hn).
Qed.
Lemma natRec_fit_domains : forall phi rho motive z s major rest,
  SpineModel.TeleFit (em_cval m) env phi rho (cv_type (toConstantVal B.natRecRaw))
    [motive;z;s;major] rest ->
  motive ∈ˢ @N.natMotiveSpace V C M H (phi uParamName) /\
  z ∈ˢ app motive (P.empty C M) /\
  s ∈ˢ @N.natStepSpace V C M H motive /\ major ∈ˢ Ordinals.omega C M.
Proof.
  intros phi rho motive z s major rest hf.
  cbn [B.natRecRaw toConstantVal cv_type] in hf.
  inversion hf as [|? ? ? ? ? ? ha hf1]; subst; clear hf.
  inversion hf1 as [|? ? ? ? ? ? hb hf2]; subst; clear hf1.
  inversion hf2 as [|? ? ? ? ? ? hc hf3]; subst; clear hf2.
  inversion hf3 as [|? ? ? ? ? ? hd hf4]; subst; clear hf3.
  rewrite (@BuiltinInterpretation.natRecMotive_interp V C M H env (em_cval m) find_nat val_nat) in ha.
  rewrite (@BuiltinInterpretation.natRecSucc_interp V C M H env (em_cval m) find_nat find_succ val_nat val_succ) in hc.
  rewrite (@BuiltinInterpretation.natT_interp V C M H env (em_cval m) find_nat val_nat) in hd.
  cbn [interp push] in hb,hc; rewrite find_zero,val_zero in hb; auto.
Qed.
Lemma zeroTower_slots : forall u motive z s,
  motive ∈ˢ @N.natMotiveSpace V C M H u -> z ∈ˢ app motive (P.empty C M) ->
  s ∈ˢ @N.natStepSpace V C M H motive -> SpineModel.Slots (zeroTower u) [motive;z;s].
Proof.
  intros u motive z s hm hz hs.
  pose proof (zeroTower_mem u) as hf; unfold zeroTowerType in hf.
  eapply SpineModel.slots_cons_piV; [exact hf|exact hm|apply IsTy_piV|].
  pose proof (@app_mem_piV V ST _ _ _ _ hf hm) as hf1.
  eapply SpineModel.slots_cons_piV; [exact hf1|exact hz| |].
  - apply (@IsTy_of_mem_typeU V ST u); apply (@N.natMotive_apply V C M H);
      [exact hm|apply (Ordinals.empty_mem_omega M H)].
  - pose proof (@app_mem_piV V ST _ _ _ _ hf1 hz) as hf2.
    eapply SpineModel.slots_cons_piV; [exact hf2|exact hs|apply IsTy_piV|constructor].
Qed.
Lemma succTower_slots : forall u motive z s n,
  motive ∈ˢ @N.natMotiveSpace V C M H u -> z ∈ˢ app motive (P.empty C M) ->
  s ∈ˢ @N.natStepSpace V C M H motive -> n ∈ˢ Ordinals.omega C M ->
  SpineModel.Slots (succTower u) [motive;z;s;n].
Proof.
  intros u motive z s n hm hz hs hn.
  pose proof (succTower_mem u) as hf; unfold succTowerType in hf.
  eapply SpineModel.slots_cons_piV; [exact hf|exact hm|apply IsTy_piV|].
  pose proof (@app_mem_piV V ST _ _ _ _ hf hm) as hf1.
  eapply SpineModel.slots_cons_piV; [exact hf1|exact hz| |].
  - apply (@IsTy_of_mem_typeU V ST u); apply (@N.natMotive_apply V C M H);
      [exact hm|apply (Ordinals.empty_mem_omega M H)].
  - pose proof (@app_mem_piV V ST _ _ _ _ hf1 hz) as hf2.
    eapply SpineModel.slots_cons_piV; [exact hf2|exact hs|apply IsTy_piV|].
    pose proof (@app_mem_piV V ST _ _ _ _ hf2 hs) as hf3.
    eapply SpineModel.slots_cons_piV; [exact hf3|exact hn|apply N.IsTy_omega|constructor].
Qed.
Lemma installed_type_wd : forall ci c,
  Env_find env c = Some ci -> forall phi rho,
  WellDenoted (em_cval m) env phi rho (cv_type (toConstantVal ci)).
Proof.
  intros ci c hf phi rho; exact (proj1 (@em_mem V ST env m ci (proj1 (@Env_find_In env c ci hf)) phi rho)).
Qed.
Theorem zero_rule_law : forall phi,
  PlainRule.Law (em_cval m) env phi (cv_type (toConstantVal B.natRecRaw))
    (cv_type (toConstantVal B.natZeroRaw)) zeroRhs
    (@N.natRecV V C M H (phi uParamName)) (P.empty C M) (zeroTower (phi uParamName)) 3 3 0 0.
Proof.
  intro phi; constructor.
  - exact (@installed_type_wd B.natRecRaw natRecName find_rec phi).
  - exact (@installed_type_wd B.natZeroRaw natZeroName find_zero phi).
  - intro rho; split; [apply rhs_wellDenoted; left; reflexivity|apply zero_rhs_interp].
  - intros rho xs ys restR restC hx hy hfr hfc.
    destruct xs as [|motive [|z [|s [|x xs]]]]; try discriminate.
    destruct ys; [|discriminate].
    cbn [app firstn skipn SpineModel.apps] in *.
    destruct (@natRec_fit_domains phi rho motive z s (P.empty C M) restR hfr) as [hm [hz [hs hn]]].
    split; [exact (@zero_rule_equation (phi uParamName) motive z s hm hz hs)|].
    exact (@zeroTower_slots (phi uParamName) motive z s hm hz hs).
Qed.
Theorem succ_rule_law : forall phi,
  PlainRule.Law (em_cval m) env phi (cv_type (toConstantVal B.natRecRaw))
    (cv_type (toConstantVal B.natSuccRaw)) succRhs
    (@N.natRecV V C M H (phi uParamName)) (@N.natSuccV V C M H)
    (succTower (phi uParamName)) 3 3 0 1.
Proof.
  intro phi; constructor.
  - exact (@installed_type_wd B.natRecRaw natRecName find_rec phi).
  - exact (@installed_type_wd B.natSuccRaw natSuccName find_succ phi).
  - intro rho; split; [apply rhs_wellDenoted; right; reflexivity|apply succ_rhs_interp].
  - intros rho xs ys restR restC hx hy hfr hfc.
    destruct xs as [|motive [|z [|s [|x xs]]]]; try discriminate.
    destruct ys as [|n [|y ys]]; try discriminate.
    cbn [app firstn skipn SpineModel.apps] in *.
    destruct (@natRec_fit_domains phi rho motive z s (app (@N.natSuccV V C M H) n) restR hfr) as [hm [hz [hs hmajor]]].
    inversion hfc; subst.
    assert (hn : n ∈ˢ Ordinals.omega C M).
    { match goal with h : n ∈ˢ interp _ _ _ _ _ |- _ =>
        rewrite (@BuiltinInterpretation.natT_interp V C M H env (em_cval m) find_nat val_nat) in h; exact h end. }
    split; [exact (@succ_rule_equation (phi uParamName) motive z s n hm hz hs hn)|].
    exact (@succTower_slots (phi uParamName) motive z s n hm hz hs hn).
Qed.
End Laws.
Section Installed.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Theorem installed_zero_red_sound : forall env (m : EnvModel env)
  (fresh : Env_find env natName = None) (freshZero : Env_find env natZeroName = None)
  (freshSucc : Env_find env natSuccName = None) (freshRec : Env_find env natRecName = None)
  phi Gamma l motive z s,
  RedSem (@NatInstall.recModel V C M H env m fresh freshZero freshSucc freshRec) phi Gamma
    (mkAppN (EConst natRecName [l]) [motive;z;s;EConst natZeroName []])
    (mkAppN (instL [uParamName] [l] zeroRhs) [motive;z;s]).
Proof.
  intros env m fresh freshZero freshSucc freshRec phi Gamma l motive z s.
  apply (@zero_red_sound V C M H (B.natInstalledEnv env)
    (@NatInstall.recModel V C M H env m fresh freshZero freshSucc freshRec)); reflexivity.
Qed.
Theorem installed_succ_red_sound : forall env (m : EnvModel env)
  (fresh : Env_find env natName = None) (freshZero : Env_find env natZeroName = None)
  (freshSucc : Env_find env natSuccName = None) (freshRec : Env_find env natRecName = None)
  phi Gamma l motive z s n,
  RedSem (@NatInstall.recModel V C M H env m fresh freshZero freshSucc freshRec) phi Gamma
    (mkAppN (EConst natRecName [l]) [motive;z;s;EApp (EConst natSuccName []) n])
    (mkAppN (instL [uParamName] [l] succRhs) [motive;z;s;n]).
Proof.
  intros env m fresh freshZero freshSucc freshRec phi Gamma l motive z s n.
  apply (@succ_red_sound V C M H (B.natInstalledEnv env)
    (@NatInstall.recModel V C M H env m fresh freshZero freshSucc freshRec)); reflexivity.
Qed.
End Installed.
End NatIota.
Print Assumptions NatIota.zero_rule_equation.
Print Assumptions NatIota.succ_rule_equation.
Print Assumptions NatIota.installed_zero_red_sound.
Print Assumptions NatIota.installed_succ_red_sound.
