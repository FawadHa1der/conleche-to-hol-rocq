(** The stored Quot rule RHSs and their value-level computation contracts.
    Constructor and recursor telescope fits are derived separately at firing
    sites; this file does not assume an arbitrary iota equation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Quotient Syntax
  Denotes Semantics BasisSyntax Frontend Kernel KernelMonotone SpineModel
  QuotSignatures QuotInterpretation QuotInstall PlainRule.
Import ListNotations.
Set Implicit Arguments.
Module QuotIota.
Module B := BasisSyntax.
Module Q := Quotients.
Definition liftRhs := match B.quotLiftStored with CIRec _ _ _ (r::_) => rr_rhs r | _ => EBVar 0 end.
Definition indRhs := match B.quotIndStored with CIRec _ _ _ (r::_) => rr_rhs r | _ => EBVar 0 end.
Definition sourceEnv := B.quotInstalledEnv (B.eqFormerEnv Env_empty).
Lemma lift_rhs_checked : exists T, inferType 200 sourceEnv [] liftRhs = Some T.
Proof. eexists; vm_compute; reflexivity. Qed.
Lemma ind_rhs_checked : exists T, inferType 200 sourceEnv [] indRhs = Some T.
Proof. eexists; vm_compute; reflexivity. Qed.
Section Laws.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Variable (env : Env) (m : EnvModel env).
Hypothesis find_quot : Env_find env quotName = Some B.quotRaw.
Hypothesis find_mk : Env_find env quotMkName = Some B.quotMkRaw.
Hypothesis find_eq : Env_find env eqName = Some eqCI.
Hypothesis find_lift : Env_find env quotLiftName = Some B.quotLiftStored.
Hypothesis find_ind : Env_find env quotIndName = Some B.quotIndStored.
Hypothesis find_sound : Env_find env quotSoundName = Some B.quotSoundRaw.
Hypothesis val_quot : forall psi, em_cval m quotName psi = @Q.quotV V C M H (psi uParamName).
Hypothesis val_mk : forall psi, em_cval m quotMkName psi = @Q.quotMkV V C M H (psi uParamName).
Definition liftTower u v := lamV (typeU u) (fun A => lamV (@Q.relSpace V C M H A) (fun R =>
  lamV (typeU v) (fun D => lamV (piV A (fun _ => D)) (fun f =>
    lamV (@Q.quotInvSpace V C M H A R f) (fun _ => lamV A (fun a => app f a)))))).
Definition liftTowerType u v := piV (typeU u) (fun A => piV (@Q.relSpace V C M H A) (fun R =>
  piV (typeU v) (fun D => piV (piV A (fun _ => D)) (fun f =>
    piV (@Q.quotInvSpace V C M H A R f) (fun _ => piV A (fun _ => D)))))).
Definition indTower u := lamV (typeU u) (fun A => lamV (@Q.relSpace V C M H A) (fun R =>
  lamV (@Q.quotIndMotive V C M H u A R) (fun motive =>
    lamV (@Q.quotIndMinor V C M H u A R motive) (fun f => lamV A (fun a => app f a))))).
Lemma lift_rhs_interp : forall phi rho,
  interp (em_cval m) env phi rho liftRhs = liftTower (phi uParamName) (phi vParamName).
Proof.
  intros phi rho; cbn [liftRhs B.quotLiftStored B.pinRecParams B.pinRuleParams B.quotLiftRaw B.rule rr_rhs map
    B.quotRel B.prop B.quotLiftF B.quotLiftH B.ap2 B.ap3 B.u B.v interp push Level_eval].
  rewrite find_eq; unfold liftTower.
  apply (@lamV_congr V ST); intros A hA.
  apply (@lamV_congr V ST); intros R hR.
  apply (@lamV_congr V ST); intros D hD.
  apply (@lamV_congr V ST); intros f hf.
  assert (hInv : piV A (fun a => piV A (fun b =>
      piV (app (app R a) b) (fun _ =>
        app (app (app (em_cval m eqName (Level_substFn phi [uParamName] [B.v])) D)
          (app f a)) (app f b)))) = @Q.quotInvSpace V C M H A R f).
  { unfold Q.quotInvSpace; apply (@piV_congr V ST); intros a ha.
    apply (@piV_congr V ST); intros b hb.
    apply (@piV_congr V ST); intros r hr.
    apply (@em_eq_law V ST env m eqCI B.v phi D (app f a) (app f b)); auto.
    - exact (@app_mem_piV V ST A f a (fun _ => D) hf ha).
    - exact (@app_mem_piV V ST A f b (fun _ => D) hf hb). }
  cbn [eqCI B.eqRaw toConstantVal cv_lparams].
  rewrite hInv; reflexivity.
Qed.
Lemma ind_rhs_interp : forall phi rho,
  interp (em_cval m) env phi rho indRhs = indTower (phi uParamName).
Proof.
  intros phi rho; cbn [indRhs B.quotIndStored B.pinRecParams B.pinRuleParams B.quotIndRaw B.rule rr_rhs map
    B.quotRel B.prop B.quotIndMotive B.quotIndMk B.ap2 B.ap3 B.u interp push Level_eval].
  rewrite find_quot,find_mk,val_quot,val_mk; unfold indTower.
  cbn [B.quotRaw B.quotMkRaw toConstantVal cv_lparams].
  replace (Level_substFn phi [uParamName] [B.u] uParamName) with (phi uParamName) by reflexivity.
  apply (@lamV_congr V ST); intros A hA.
  apply (@lamV_congr V ST); intros R hR.
  unfold ST in *.
  rewrite (@Q.quotV_app V C M H (phi uParamName) A R hA hR).
  unfold Q.quotIndMotive; apply (@lamV_congr V ST); intros motive hm.
  assert (hmn : piV A (fun a => app motive
    (app (app (app (@Q.quotMkV V C M H (phi uParamName)) A) R) a)) =
    @Q.quotIndMinor V C M H (phi uParamName) A R motive).
  { unfold Q.quotIndMinor; apply (@piV_congr V ST); intros a ha.
    f_equal; exact (@Q.quotMkV_app V C M H (phi uParamName) A R a hA hR ha). }
  unfold ST in hmn; rewrite hmn; reflexivity.
Qed.
Lemma rhs_wellDenoted : forall rhs,
  rhs = liftRhs \/ rhs = indRhs -> forall phi rho, WellDenoted (em_cval m) env phi rho rhs.
Proof.
  intros rhs hr phi rho.
  assert (hi : EnvIncludes sourceEnv env).
  { apply EnvIncludes_of_members; intros ci [<-|[<-|[<-|[<-|[<-|[<-|hc]]]]]];
    [exact find_sound|exact find_ind|exact find_lift|exact find_mk|exact find_quot|exact find_eq|contradiction]. }
  destruct hr as [he|he]; subst rhs.
  - destruct lift_rhs_checked as [T ht].
    pose proof (infer_env_mono sourceEnv env hi [] liftRhs T (inferType_sound 200 sourceEnv [] liftRhs T ht)) as h.
    exact (proj1 (infer_sound env m phi [] liftRhs T h rho I)).
  - destruct ind_rhs_checked as [T ht].
    pose proof (infer_env_mono sourceEnv env hi [] indRhs T (inferType_sound 200 sourceEnv [] indRhs T ht)) as h.
    exact (proj1 (infer_sound env m phi [] indRhs T h rho I)).
Qed.
Lemma liftTower_mem : forall u v, liftTower u v ∈ˢ liftTowerType u v.
Proof.
  intros; unfold liftTower,liftTowerType.
  apply (@lamV_mem V ST); [intros A hA|intros; apply IsTy_piV].
  apply (@lamV_mem V ST); [intros R hR|intros; apply IsTy_piV].
  apply (@lamV_mem V ST); [intros D hD|intros; apply IsTy_piV].
  apply (@lamV_mem V ST); [intros f hf|intros; apply IsTy_piV].
  apply (@lamV_mem V ST); [intros h hh|intros; apply IsTy_piV].
  apply (@lamV_mem V ST).
  - intros a ha; exact (@app_mem_piV V ST A f a (fun _ => D) hf ha).
  - intros; exact (@IsTy_of_mem_typeU V ST v D hD).
Qed.
Lemma liftTower_app : forall u v A R D f h a,
  A ∈ˢ typeU u -> R ∈ˢ @Q.relSpace V C M H A -> D ∈ˢ typeU v ->
  f ∈ˢ piV A (fun _ => D) -> h ∈ˢ @Q.quotInvSpace V C M H A R f -> a ∈ˢ A ->
  SpineModel.apps (liftTower u v) [A;R;D;f;h;a] = app f a.
Proof.
  intros u v A R D f h a hA hR hD hf hh ha; cbn [SpineModel.apps]; unfold liftTower.
  rewrite (@app_lamV V ST _ _ _ hA),(@app_lamV V ST _ _ _ hR),
    (@app_lamV V ST _ _ _ hD),(@app_lamV V ST _ _ _ hf),
    (@app_lamV V ST _ _ _ hh),(@app_lamV V ST _ _ _ ha); reflexivity.
Qed.
Lemma liftInv_interp : forall phi rho A R D f,
  D ∈ˢ typeU (phi vParamName) -> f ∈ˢ piV A (fun _ => D) ->
  interp (em_cval m) env phi (push f (push D (push R (push A rho)))) B.quotLiftH =
  @Q.quotInvSpace V C M H A R f.
Proof.
  intros phi rho A R D f hD hf.
  cbn [B.quotLiftH B.ap2 B.ap3 B.v interp push]; rewrite find_eq.
  unfold Q.quotInvSpace; apply (@piV_congr V ST); intros a ha.
  apply (@piV_congr V ST); intros b hb.
  apply (@piV_congr V ST); intros r hr.
  apply (@em_eq_law V ST env m eqCI B.v phi D (app f a) (app f b)); auto.
  - exact (@app_mem_piV V ST A f a (fun _ => D) hf ha).
  - exact (@app_mem_piV V ST A f b (fun _ => D) hf hb).
Qed.
Lemma mk_fit_domains : forall phi rho A R a rest,
  SpineModel.TeleFit (em_cval m) env phi rho (cv_type (toConstantVal B.quotMkRaw)) [A;R;a] rest ->
  A ∈ˢ typeU (phi uParamName) /\ R ∈ˢ @Q.relSpace V C M H A /\ a ∈ˢ A.
Proof.
  intros phi rho A R a rest hfit; cbn [B.quotMkRaw toConstantVal cv_type] in hfit.
  inversion hfit as [|? ? ? ? ? ? hA hfit1]; subst; clear hfit.
  inversion hfit1 as [|? ? ? ? ? ? hR hfit2]; subst; clear hfit1.
  inversion hfit2 as [|? ? ? ? ? ? ha hfit3]; subst; clear hfit2.
  exact (conj hA (conj hR ha)).
Qed.
Lemma lift_fit_domains : forall phi rho A R D f h q rest,
  SpineModel.TeleFit (em_cval m) env phi rho (cv_type (toConstantVal B.quotLiftRaw)) [A;R;D;f;h;q] rest ->
  A ∈ˢ typeU (phi uParamName) /\ R ∈ˢ @Q.relSpace V C M H A /\ D ∈ˢ typeU (phi vParamName) /\
  f ∈ˢ piV A (fun _ => D) /\ h ∈ˢ @Q.quotInvSpace V C M H A R f /\
  q ∈ˢ @Q.quotSet V C M H (phi uParamName) A R.
Proof.
  intros phi rho A R D f h q rest hfit; cbn [B.quotLiftRaw toConstantVal cv_type] in hfit.
  inversion hfit as [|? ? ? ? ? ? hA hfit1]; subst; clear hfit.
  inversion hfit1 as [|? ? ? ? ? ? hR hfit2]; subst; clear hfit1.
  inversion hfit2 as [|? ? ? ? ? ? hD hfit3]; subst; clear hfit2.
  inversion hfit3 as [|? ? ? ? ? ? hf hfit4]; subst; clear hfit3.
  inversion hfit4 as [|? ? ? ? ? ? hh hfit5]; subst; clear hfit4.
  inversion hfit5 as [|? ? ? ? ? ? hq hfit6]; subst; clear hfit5.
  rewrite liftInv_interp in hh by assumption.
  cbn [B.ap2 interp push] in hq; rewrite find_quot,val_quot in hq.
  change (q ∈ˢ app (app (@Q.quotV V C M H (phi uParamName)) A) R) in hq.
  unfold ST in hq; rewrite (@Q.quotV_app V C M H (phi uParamName) A R hA hR) in hq.
  exact (conj hA (conj hR (conj hD (conj hf (conj hh hq))))).
Qed.
Lemma liftTower_slots : forall u v A R D f h a,
  A ∈ˢ typeU u -> R ∈ˢ @Q.relSpace V C M H A -> D ∈ˢ typeU v ->
  f ∈ˢ piV A (fun _ => D) -> h ∈ˢ @Q.quotInvSpace V C M H A R f -> a ∈ˢ A ->
  SpineModel.Slots (liftTower u v) [A;R;D;f;h;a].
Proof.
  intros u v A R D f h a hA hR hD hf hh ha.
  pose proof (liftTower_mem u v) as ht; unfold liftTowerType in ht.
  eapply SpineModel.slots_cons_piV; [exact ht|exact hA|apply IsTy_typeU|].
  pose proof (@app_mem_piV V ST _ _ _ _ ht hA) as h1.
  eapply SpineModel.slots_cons_piV; [exact h1|exact hR|apply IsTy_piV|].
  pose proof (@app_mem_piV V ST _ _ _ _ h1 hR) as h2.
  eapply SpineModel.slots_cons_piV; [exact h2|exact hD|apply IsTy_typeU|].
  pose proof (@app_mem_piV V ST _ _ _ _ h2 hD) as h3.
  eapply SpineModel.slots_cons_piV; [exact h3|exact hf|apply IsTy_piV|].
  pose proof (@app_mem_piV V ST _ _ _ _ h3 hf) as h4.
  eapply SpineModel.slots_cons_piV; [exact h4|exact hh|apply IsTy_piV|].
  pose proof (@app_mem_piV V ST _ _ _ _ h4 hh) as h5.
  eapply SpineModel.slots_cons_piV; [exact h5|exact ha| |constructor].
  exact (@IsTy_of_mem_typeU V ST u A hA).
Qed.
Lemma lift_rule_equation : forall u v A R D f h A' R' a,
  A ∈ˢ typeU u -> R ∈ˢ @Q.relSpace V C M H A -> D ∈ˢ typeU v ->
  f ∈ˢ piV A (fun _ => D) -> h ∈ˢ @Q.quotInvSpace V C M H A R f ->
  A' ∈ˢ typeU u -> R' ∈ˢ @Q.relSpace V C M H A' -> a ∈ˢ A' ->
  SpineModel.apps (@Q.quotMkV V C M H u) [A';R';a] ∈ˢ @Q.quotSet V C M H u A R ->
  SpineModel.apps (@Q.quotLiftV V C M H u v)
    [A;R;D;f;h;SpineModel.apps (@Q.quotMkV V C M H u) [A';R';a]] =
    SpineModel.apps (liftTower u v) [A;R;D;f;h;a] /\ a ∈ˢ A.
Proof.
  intros u v A R D f h A' R' a hA hR hD hf hh hA' hR' ha hq.
  cbn [SpineModel.apps] in hq |- *; unfold ST in *.
  rewrite (@Q.quotMkV_app V C M H u A' R' a hA' hR' ha) in hq |- *.
  destruct (@Q.quotClass_of_mem V C M H u A R A' R' a hA hA' ha hq) as [haA he].
  split; [|exact haA].
  rewrite (@Q.quotLiftV_app V C M H u v A R D f h hA hR hD hf hh),he.
  rewrite (@Q.quotLiftR_beta V C M H u A R f a hA haA (@Q.quotInv_of_mem V C M H A R f h hh)).
  symmetry; exact (@liftTower_app u v A R D f h a hA hR hD hf hh haA).
Qed.
Lemma installed_type_wd : forall ci c,
  Env_find env c = Some ci -> forall phi rho,
  WellDenoted (em_cval m) env phi rho (cv_type (toConstantVal ci)).
Proof.
  intros ci c hfind phi rho; exact (proj1 (@em_mem V ST env m ci (proj1 (@Env_find_In env c ci hfind)) phi rho)).
Qed.
Theorem lift_rule_law : forall phi,
  PlainRule.Law (em_cval m) env phi (cv_type (toConstantVal B.quotLiftStored))
    (cv_type (toConstantVal B.quotMkRaw)) liftRhs
    (@Q.quotLiftV V C M H (phi uParamName) (phi vParamName))
    (@Q.quotMkV V C M H (phi uParamName)) (liftTower (phi uParamName) (phi vParamName)) 5 5 2 1.
Proof.
  intro phi; constructor.
  - exact (@installed_type_wd B.quotLiftStored quotLiftName find_lift phi).
  - exact (@installed_type_wd B.quotMkRaw quotMkName find_mk phi).
  - intro rho; split; [apply rhs_wellDenoted; left; reflexivity|apply lift_rhs_interp].
  - intros rho xs ys restR restC hx hy hfr hfc.
    destruct xs as [|A [|R [|D [|f [|h [|extra xs]]]]]]; try discriminate.
    destruct ys as [|A' [|R' [|a [|extra ys]]]]; try discriminate.
    cbn [app firstn skipn] in *.
    destruct (@lift_fit_domains phi rho A R D f h _ restR hfr) as [hA [hR [hD [hf [hh hq]]]]].
    destruct (@mk_fit_domains phi rho A' R' a restC hfc) as [hA' [hR' ha]].
    destruct (@lift_rule_equation (phi uParamName) (phi vParamName) A R D f h A' R' a
      hA hR hD hf hh hA' hR' ha hq) as [he haA].
    split; [exact he|exact (@liftTower_slots (phi uParamName) (phi vParamName) A R D f h a hA hR hD hf hh haA)].
Qed.
Definition indTowerType u := piV (typeU u) (fun A => piV (@Q.relSpace V C M H A) (fun R =>
  piV (@Q.quotIndMotive V C M H u A R) (fun motive =>
    piV (@Q.quotIndMinor V C M H u A R motive) (fun _ =>
      piV A (fun a => app motive (@Q.quotClass V C M H u A R a)))))).
Lemma indTower_mem : forall u, indTower u ∈ˢ indTowerType u.
Proof.
  intro u; unfold indTower,indTowerType.
  apply (@lamV_mem V ST); [intros A hA|intros; apply IsTy_piV].
  apply (@lamV_mem V ST); [intros R hR|intros; apply IsTy_piV].
  apply (@lamV_mem V ST); [intros motive hm|intros; apply IsTy_piV].
  apply (@lamV_mem V ST); [intros f hf|intros; apply IsTy_piV].
  apply (@lamV_mem V ST).
  - intros a ha; exact (@app_mem_piV V ST A f a
      (fun a => app motive (@Q.quotClass V C M H u A R a)) hf ha).
  - intros a ha; apply (@IsTy_of_mem_typeU V ST 0).
    exact (@app_mem_piV V ST (@Q.quotSet V C M H u A R) motive
      (@Q.quotClass V C M H u A R a) (fun _ => typeU 0) hm
      (@Q.quotClass_mem V C M H u A R a ha)).
Qed.
Lemma indTower_eq_pt : forall u, indTower u = pt.
Proof.
  intro u; unfold indTower.
  apply (@lamV_eq_pt V ST); intros A hA.
  apply (@lamV_eq_pt V ST); intros R hR.
  apply (@lamV_eq_pt V ST); intros motive hm.
  apply (@lamV_eq_pt V ST); intros f hf.
  apply (@lamV_eq_pt V ST); intros a ha.
  pose proof (@app_mem_piV V ST A f a
    (fun a => app motive (@Q.quotClass V C M H u A R a)) hf ha) as hv.
  pose proof (@app_mem_piV V ST (@Q.quotSet V C M H u A R) motive
    (@Q.quotClass V C M H u A R a) (fun _ => typeU 0) hm
    (@Q.quotClass_mem V C M H u A R a ha)) as hp.
  exact (@eq_pt_of_mem_univ_zero V ST _ _ hp hv).
Qed.
Lemma indMotive_interp : forall phi rho A R,
  A ∈ˢ typeU (phi uParamName) -> R ∈ˢ @Q.relSpace V C M H A ->
  interp (em_cval m) env phi (push R (push A rho)) B.quotIndMotive =
    @Q.quotIndMotive V C M H (phi uParamName) A R.
Proof.
  intros phi rho A R hA hR; cbn [B.quotIndMotive B.ap2 B.prop interp push].
  rewrite find_quot,val_quot; unfold Q.quotIndMotive.
  change (piV (app (app (@Q.quotV V C M H (phi uParamName)) A) R) (fun _ => typeU 0) =
    piV (@Q.quotSet V C M H (phi uParamName) A R) (fun _ => typeU 0)).
  unfold ST in *; now rewrite (@Q.quotV_app V C M H (phi uParamName) A R hA hR).
Qed.
Lemma indMinor_interp : forall phi rho A R motive,
  A ∈ˢ typeU (phi uParamName) -> R ∈ˢ @Q.relSpace V C M H A ->
  interp (em_cval m) env phi (push motive (push R (push A rho))) B.quotIndMk =
    @Q.quotIndMinor V C M H (phi uParamName) A R motive.
Proof.
  intros phi rho A R motive hA hR; cbn [B.quotIndMk B.ap3 B.ap2 interp push].
  rewrite find_mk,val_mk; unfold Q.quotIndMinor.
  change (piV A (fun a => app motive (app (app (app (@Q.quotMkV V C M H (phi uParamName)) A) R) a)) =
    piV A (fun a => app motive (@Q.quotClass V C M H (phi uParamName) A R a))).
  apply (@piV_congr V ST); intros a ha; f_equal.
  exact (@Q.quotMkV_app V C M H (phi uParamName) A R a hA hR ha).
Qed.
Lemma ind_fit_domains : forall phi rho A R motive f q rest,
  SpineModel.TeleFit (em_cval m) env phi rho (cv_type (toConstantVal B.quotIndRaw)) [A;R;motive;f;q] rest ->
  A ∈ˢ typeU (phi uParamName) /\ R ∈ˢ @Q.relSpace V C M H A /\
  motive ∈ˢ @Q.quotIndMotive V C M H (phi uParamName) A R /\
  f ∈ˢ @Q.quotIndMinor V C M H (phi uParamName) A R motive /\
  q ∈ˢ @Q.quotSet V C M H (phi uParamName) A R.
Proof.
  intros phi rho A R motive f q rest hfit; cbn [B.quotIndRaw toConstantVal cv_type] in hfit.
  inversion hfit as [|? ? ? ? ? ? hA hfit1]; subst; clear hfit.
  inversion hfit1 as [|? ? ? ? ? ? hR hfit2]; subst; clear hfit1.
  inversion hfit2 as [|? ? ? ? ? ? hm hfit3]; subst; clear hfit2.
  inversion hfit3 as [|? ? ? ? ? ? hf hfit4]; subst; clear hfit3.
  inversion hfit4 as [|? ? ? ? ? ? hq hfit5]; subst; clear hfit4.
  rewrite indMotive_interp in hm by assumption.
  rewrite indMinor_interp in hf by assumption.
  cbn [B.ap2 interp push] in hq; rewrite find_quot,val_quot in hq.
  change (q ∈ˢ app (app (@Q.quotV V C M H (phi uParamName)) A) R) in hq.
  unfold ST in hq; rewrite (@Q.quotV_app V C M H (phi uParamName) A R hA hR) in hq.
  exact (conj hA (conj hR (conj hm (conj hf hq)))).
Qed.
Lemma indTower_slots : forall u A R motive f a,
  A ∈ˢ typeU u -> R ∈ˢ @Q.relSpace V C M H A ->
  motive ∈ˢ @Q.quotIndMotive V C M H u A R ->
  f ∈ˢ @Q.quotIndMinor V C M H u A R motive -> a ∈ˢ A ->
  SpineModel.Slots (indTower u) [A;R;motive;f;a].
Proof.
  intros u A R motive f a hA hR hm hf ha.
  pose proof (indTower_mem u) as ht; unfold indTowerType in ht.
  eapply SpineModel.slots_cons_piV; [exact ht|exact hA|apply IsTy_typeU|].
  pose proof (@app_mem_piV V ST _ _ _ _ ht hA) as h1.
  eapply SpineModel.slots_cons_piV; [exact h1|exact hR|apply IsTy_piV|].
  pose proof (@app_mem_piV V ST _ _ _ _ h1 hR) as h2.
  eapply SpineModel.slots_cons_piV; [exact h2|exact hm|apply IsTy_piV|].
  pose proof (@app_mem_piV V ST _ _ _ _ h2 hm) as h3.
  eapply SpineModel.slots_cons_piV; [exact h3|exact hf|apply IsTy_piV|].
  pose proof (@app_mem_piV V ST _ _ _ _ h3 hf) as h4.
  eapply SpineModel.slots_cons_piV; [exact h4|exact ha| |constructor].
  exact (@IsTy_of_mem_typeU V ST u A hA).
Qed.
Theorem ind_rule_law : forall phi,
  PlainRule.Law (em_cval m) env phi (cv_type (toConstantVal B.quotIndStored))
    (cv_type (toConstantVal B.quotMkRaw)) indRhs (@Q.quotIndV V C M)
    (@Q.quotMkV V C M H (phi uParamName)) (indTower (phi uParamName)) 4 4 2 1.
Proof.
  intro phi; constructor.
  - exact (@installed_type_wd B.quotIndStored quotIndName find_ind phi).
  - exact (@installed_type_wd B.quotMkRaw quotMkName find_mk phi).
  - intro rho; split; [apply rhs_wellDenoted; right; reflexivity|apply ind_rhs_interp].
  - intros rho xs ys restR restC hx hy hfr hfc.
    destruct xs as [|A [|R [|motive [|f [|extra xs]]]]]; try discriminate.
    destruct ys as [|A' [|R' [|a [|extra ys]]]]; try discriminate.
    cbn [app firstn skipn] in *.
    destruct (@ind_fit_domains phi rho A R motive f _ restR hfr) as [hA [hR [hm [hf hq]]]].
    destruct (@mk_fit_domains phi rho A' R' a restC hfc) as [hA' [hR' ha]].
    cbn [SpineModel.apps] in hq; unfold ST in hq.
    rewrite (@Q.quotMkV_app V C M H (phi uParamName) A' R' a hA' hR' ha) in hq.
    destruct (@Q.quotClass_of_mem V C M H (phi uParamName) A R A' R' a hA hA' ha hq) as [haA _].
    split.
    + rewrite indTower_eq_pt.
      assert (hp : @Q.quotIndV V C M = @pt V ST) by reflexivity.
      now rewrite hp,!SpineModel.apps_pt.
    + exact (@indTower_slots (phi uParamName) A R motive f a hA hR hm hf haA).
Qed.
End Laws.
End QuotIota.
Print Assumptions QuotIota.lift_rhs_interp.
Print Assumptions QuotIota.ind_rhs_interp.
Print Assumptions QuotIota.lift_rule_law.
Print Assumptions QuotIota.ind_rule_law.
