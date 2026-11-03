(** The actual pinned quotient signatures denote the derived value types. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Quotient Syntax Denotes
  Semantics BasisSyntax Frontend KernelMonotone QuotSignatures.
Import ListNotations.
Set Implicit Arguments.
Module QuotInterpretation.
Module B := BasisSyntax.
Module Q := Quotients.
Section Values.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Variable (env : Env) (m : EnvModel env).
Hypothesis find_quot : Env_find env quotName = Some B.quotRaw.
Hypothesis find_mk : Env_find env quotMkName = Some B.quotMkRaw.
Hypothesis find_eq : Env_find env eqName = Some eqCI.
Hypothesis val_quot : forall psi, em_cval m quotName psi = @Q.quotV V C M H (psi uParamName).
Hypothesis val_mk : forall psi, em_cval m quotMkName psi = @Q.quotMkV V C M H (psi uParamName).

Lemma quot_type_interp : forall phi rho,
  interp (em_cval m) env phi rho (cv_type (toConstantVal B.quotRaw)) =
  piV (typeU (phi uParamName)) (fun A => piV (@Q.relSpace V C M H A) (fun _ => typeU (phi uParamName))).
Proof. reflexivity. Qed.
Lemma mk_type_interp : forall phi rho,
  interp (em_cval m) env phi rho (cv_type (toConstantVal B.quotMkRaw)) =
  piV (typeU (phi uParamName)) (fun A => piV (@Q.relSpace V C M H A) (fun R =>
    piV A (fun _ => @Q.quotSet V C M H (phi uParamName) A R))).
Proof.
  intros phi rho; cbn [B.quotMkRaw B.quotRel B.prop B.ap2 B.u toConstantVal cv_type interp push Level_eval].
  rewrite find_quot, val_quot.
  apply (@piV_congr V ST); intros A hA.
  apply (@piV_congr V ST); intros R hR.
  apply (@piV_congr V ST); intros a ha.
  exact (@Q.quotV_app V C M H (phi uParamName) A R hA hR).
Qed.
Lemma lift_type_interp : forall phi rho,
  interp (em_cval m) env phi rho (cv_type (toConstantVal B.quotLiftRaw)) =
  piV (typeU (phi uParamName)) (fun A => piV (@Q.relSpace V C M H A) (fun R =>
    piV (typeU (phi vParamName)) (fun D => piV (piV A (fun _ => D)) (fun f =>
      piV (@Q.quotInvSpace V C M H A R f)
        (fun _ => piV (@Q.quotSet V C M H (phi uParamName) A R) (fun _ => D)))))).
Proof.
  intros phi rho; cbn [B.quotLiftRaw B.quotRel B.prop B.quotLiftF B.quotLiftH B.ap2 B.ap3 B.u B.v
    toConstantVal cv_type interp push Level_eval].
  rewrite find_quot, find_eq, val_quot.
  apply (@piV_congr V ST); intros A hA.
  apply (@piV_congr V ST); intros R hR.
  apply (@piV_congr V ST); intros D hD.
  apply (@piV_congr V ST); intros f hf.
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
  cbn [eqCI B.eqRaw B.quotRaw toConstantVal cv_lparams].
  rewrite hInv.
  apply (@piV_congr V ST); intros h hh.
  f_equal; exact (@Q.quotV_app V C M H (phi uParamName) A R hA hR).
Qed.
Lemma ind_type_interp : forall phi rho,
  interp (em_cval m) env phi rho (cv_type (toConstantVal B.quotIndRaw)) =
  piV (typeU (phi uParamName)) (fun A => piV (@Q.relSpace V C M H A) (fun R =>
    piV (@Q.quotIndMotive V C M H (phi uParamName) A R) (fun motive =>
      piV (@Q.quotIndMinor V C M H (phi uParamName) A R motive) (fun _ =>
        piV (@Q.quotSet V C M H (phi uParamName) A R) (fun q => app motive q))))).
Proof.
  intros phi rho; cbn [B.quotIndRaw B.quotRel B.prop B.quotIndMotive B.quotIndMk B.ap2 B.ap3 B.u
    toConstantVal cv_type interp push Level_eval].
  rewrite find_quot, find_mk, val_quot, val_mk.
  cbn [B.quotRaw B.quotMkRaw toConstantVal cv_lparams Level_substFn Level_subst_go].
  replace (Level_substFn phi [uParamName] [B.u] uParamName) with (phi uParamName) by reflexivity.
  apply (@piV_congr V ST); intros A hA.
  apply (@piV_congr V ST); intros R hR.
  replace (Level_substFn phi [uParamName] [B.u] uParamName) with (phi uParamName) by reflexivity.
  change (piV (piV (app (app (@Q.quotV V C M H (phi uParamName)) A) R) (fun _ => typeU 0))
    (fun motive => piV (piV A (fun a => app motive
      (app (app (app (@Q.quotMkV V C M H (phi uParamName)) A) R) a)))
      (fun _ => piV (app (app (@Q.quotV V C M H (phi uParamName)) A) R) (fun q => app motive q))) =
    piV (@Q.quotIndMotive V C M H (phi uParamName) A R) (fun motive =>
      piV (@Q.quotIndMinor V C M H (phi uParamName) A R motive) (fun _ =>
        piV (@Q.quotSet V C M H (phi uParamName) A R) (fun q => app motive q)))).
  unfold ST in *.
  rewrite (@Q.quotV_app V C M H (phi uParamName) A R hA hR).
  unfold Q.quotIndMotive; apply (@piV_congr V ST); intros motive hm.
  assert (he : piV A (fun a => app motive (app (app (app (@Q.quotMkV V C M H (phi uParamName)) A) R) a)) =
    @Q.quotIndMinor V C M H (phi uParamName) A R motive).
  { unfold Q.quotIndMinor; apply (@piV_congr V ST); intros a ha.
    f_equal; exact (@Q.quotMkV_app V C M H (phi uParamName) A R a hA hR ha). }
  unfold ST in he; rewrite he; reflexivity.
Qed.
Lemma sound_type_interp : forall phi rho,
  interp (em_cval m) env phi rho (cv_type (toConstantVal B.quotSoundRaw)) =
  piV (typeU (phi uParamName)) (fun A => piV (@Q.relSpace V C M H A) (fun R =>
    piV A (fun a => piV A (fun b => piV (app (app R a) b)
      (fun _ => eqv (@Q.quotClass V C M H (phi uParamName) A R a)
                    (@Q.quotClass V C M H (phi uParamName) A R b)))))).
Proof.
  intros phi rho; cbn [B.quotSoundRaw B.quotRel B.prop B.ap2 B.ap3 B.u
    toConstantVal cv_type interp push Level_eval].
  rewrite find_quot, find_mk, find_eq, val_quot, !val_mk.
  cbn [B.quotRaw B.quotMkRaw eqCI B.eqRaw toConstantVal cv_lparams Level_substFn Level_subst_go].
  replace (Level_substFn phi [uParamName] [B.u] uParamName) with (phi uParamName) by reflexivity.
  apply (@piV_congr V ST); intros A hA.
  apply (@piV_congr V ST); intros R hR.
  apply (@piV_congr V ST); intros a ha.
  apply (@piV_congr V ST); intros b hb.
  apply (@piV_congr V ST); intros r hr.
  unfold ST in *.
  rewrite (@Q.quotV_app V C M H (phi uParamName) A R hA hR),
    (@Q.quotMkV_app V C M H (phi uParamName) A R a hA hR ha),
    (@Q.quotMkV_app V C M H (phi uParamName) A R b hA hR hb).
  apply (@em_eq_law V ST env m eqCI B.u phi
    (@Q.quotSet V C M H (phi uParamName) A R)
    (@Q.quotClass V C M H (phi uParamName) A R a)
    (@Q.quotClass V C M H (phi uParamName) A R b)); auto.
  - apply Q.quotSet_mem_typeU; exact hA.
  - apply Q.quotClass_mem; exact ha.
  - apply Q.quotClass_mem; exact hb.
Qed.
Lemma quot_value_in_pinned_type : forall phi rho,
  @Q.quotV V C M H (phi uParamName) ∈ˢ
    interp (em_cval m) env phi rho (cv_type (toConstantVal B.quotRaw)).
Proof. intros; rewrite quot_type_interp; apply Q.quotV_mem. Qed.
Lemma mk_value_in_pinned_type : forall phi rho,
  @Q.quotMkV V C M H (phi uParamName) ∈ˢ
    interp (em_cval m) env phi rho (cv_type (toConstantVal B.quotMkRaw)).
Proof. intros; rewrite mk_type_interp; apply Q.quotMkV_mem. Qed.
Lemma lift_value_in_pinned_type : forall phi rho,
  @Q.quotLiftV V C M H (phi uParamName) (phi vParamName) ∈ˢ
    interp (em_cval m) env phi rho (cv_type (toConstantVal B.quotLiftRaw)).
Proof. intros; rewrite lift_type_interp; apply Q.quotLiftV_mem. Qed.
Lemma ind_value_in_pinned_type : forall phi rho,
  @Q.quotIndV V C M ∈ˢ
    interp (em_cval m) env phi rho (cv_type (toConstantVal B.quotIndRaw)).
Proof. intros; rewrite ind_type_interp; apply Q.quotIndV_mem. Qed.
Lemma sound_value_in_pinned_type : forall phi rho,
  @Q.quotSoundV V C M ∈ˢ
    interp (em_cval m) env phi rho (cv_type (toConstantVal B.quotSoundRaw)).
Proof. intros; rewrite sound_type_interp; apply Q.quotSoundV_mem. Qed.

Lemma quot_signature_wellDenoted : forall phi rho,
  WellDenoted (em_cval m) env phi rho (cv_type (toConstantVal B.quotRaw)) /\
  IsTy (interp (em_cval m) env phi rho (cv_type (toConstantVal B.quotRaw))).
Proof.
  apply (@checked_closed_type_wellDenoted V ST Env_empty env m 60).
  - apply EnvIncludes_of_members; intros ci hi; contradiction.
  - exact QuotSignatures.quot_signature_checked.
Qed.
Lemma mk_signature_wellDenoted : forall phi rho,
  WellDenoted (em_cval m) env phi rho (cv_type (toConstantVal B.quotMkRaw)) /\
  IsTy (interp (em_cval m) env phi rho (cv_type (toConstantVal B.quotMkRaw))).
Proof.
  apply (@checked_closed_type_wellDenoted V ST QuotSignatures.mkBase env m 60).
  - apply EnvIncludes_of_members; intros ci [<-|hi]; [exact find_quot|contradiction].
  - exact QuotSignatures.mk_signature_checked.
Qed.
Lemma lift_signature_wellDenoted : forall phi rho,
  WellDenoted (em_cval m) env phi rho (cv_type (toConstantVal B.quotLiftRaw)) /\
  IsTy (interp (em_cval m) env phi rho (cv_type (toConstantVal B.quotLiftRaw))).
Proof.
  apply (@checked_closed_type_wellDenoted V ST QuotSignatures.liftBase env m 100).
  - apply EnvIncludes_of_members; intros ci [<-|[<-|hi]]; [exact find_quot|exact find_eq|contradiction].
  - exact QuotSignatures.lift_signature_checked.
Qed.
Lemma ind_signature_wellDenoted : forall phi rho,
  WellDenoted (em_cval m) env phi rho (cv_type (toConstantVal B.quotIndRaw)) /\
  IsTy (interp (em_cval m) env phi rho (cv_type (toConstantVal B.quotIndRaw))).
Proof.
  apply (@checked_closed_type_wellDenoted V ST QuotSignatures.indBase env m 100).
  - apply EnvIncludes_of_members; intros ci [<-|[<-|hi]]; [exact find_mk|exact find_quot|contradiction].
  - exact QuotSignatures.ind_signature_checked.
Qed.
Lemma sound_signature_wellDenoted : forall phi rho,
  WellDenoted (em_cval m) env phi rho (cv_type (toConstantVal B.quotSoundRaw)) /\
  IsTy (interp (em_cval m) env phi rho (cv_type (toConstantVal B.quotSoundRaw))).
Proof.
  apply (@checked_closed_type_wellDenoted V ST QuotSignatures.soundBase env m 100).
  - apply EnvIncludes_of_members; intros ci [<-|[<-|[<-|hi]]];
      [exact find_mk|exact find_quot|exact find_eq|contradiction].
  - exact QuotSignatures.sound_signature_checked.
Qed.
End Values.
End QuotInterpretation.
Print Assumptions QuotInterpretation.sound_value_in_pinned_type.
Print Assumptions QuotInterpretation.sound_signature_wellDenoted.
