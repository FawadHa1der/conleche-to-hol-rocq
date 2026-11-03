(** Connection of exact equality syntax and its constructed semantic tower. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge EqModel Syntax Denotes Semantics
  BasisSyntax Frontend KernelMonotone.
Import ListNotations.
Set Implicit Arguments.
Module EqInterpretation.
Module B := BasisSyntax.
Module E := EqValues.
Definition reflBase := B.eqFormerEnv Env_empty.
Definition recBase := B.eqReflEnv Env_empty.
Lemma refl_signature_checked : checkClosedType 100 reflBase (cv_type (toConstantVal B.eqReflRaw)) = true.
Proof. vm_compute; reflexivity. Qed.
Lemma rec_signature_checked : checkClosedType 150 recBase (cv_type (toConstantVal B.eqRecRaw)) = true.
Proof. vm_compute; reflexivity. Qed.
Section Values.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Variable (env : Env) (m : EnvModel env).
Hypothesis find_eq : Env_find env eqName = Some B.eqRaw.
Hypothesis find_refl : Env_find env eqReflName = Some B.eqReflRaw.
Hypothesis val_eq : forall psi, em_cval m eqName psi = @E.eqV V C M H (psi uParamName).
Hypothesis val_refl : forall psi, em_cval m eqReflName psi = P.pt C M.
Lemma refl_type_interp : forall phi rho,
  interp (em_cval m) env phi rho (cv_type (toConstantVal B.eqReflRaw)) =
  piV (typeU (phi uParamName)) (fun A => piV A (fun a => eqv a a)).
Proof.
  intros phi rho; cbn [B.eqReflRaw B.ap3 B.ap2 B.u toConstantVal cv_type interp push Level_eval].
  rewrite find_eq, val_eq.
  apply (@piV_congr V ST); intros A hA.
  apply (@piV_congr V ST); intros a ha.
  exact (@E.eqV_app V C M H (phi uParamName) A a a hA ha ha).
Qed.
Lemma rec_type_interp : forall phi rho,
  interp (em_cval m) env phi rho (cv_type (toConstantVal B.eqRecRaw)) =
    @E.eqRecType V C M H (phi uParamName) (phi B.u1Name).
Proof.
  intros phi rho; cbn [B.eqRecRaw B.eqRecMotive B.eqRecMinor B.ap3 B.ap2 B.u B.u1
    toConstantVal cv_type interp push Level_eval].
  rewrite find_eq, find_refl, !val_eq, val_refl.
  cbn [B.eqRaw B.eqReflRaw toConstantVal cv_lparams].
  unfold E.eqRecType.
  apply (@piV_congr V ST); intros A hA.
  apply (@piV_congr V ST); intros a ha.
  assert (hmot : piV A (fun b => piV
      (app (app (app (@E.eqV V C M H (phi uParamName)) A) a) b)
      (fun _ => typeU (phi B.u1Name))) = @E.eqMotiveSpace V C M H (phi B.u1Name) A a).
  { unfold E.eqMotiveSpace; apply (@piV_congr V ST); intros b hb.
    f_equal; exact (@E.eqV_app V C M H (phi uParamName) A a b hA ha hb). }
  change (piV (piV A (fun b => piV
      (app (app (app (@E.eqV V C M H (phi uParamName)) A) a) b) (fun _ => typeU (phi B.u1Name))))
    (fun motive => piV (app (app motive a) (app (app (P.pt C M) A) a))
      (fun _ => piV A (fun b => piV
        (app (app (app (@E.eqV V C M H (phi uParamName)) A) a) b)
        (fun t => app (app motive b) t)))) =
    piV (@E.eqMotiveSpace V C M H (phi B.u1Name) A a)
      (fun motive => piV (app (app motive a) (P.pt C M))
        (fun _ => piV A (fun b => piV (eqv a b) (fun t => app (app motive b) t))))).
  rewrite hmot.
  apply (@piV_congr V ST); intros motive hm.
  rewrite !(@app_pt V ST).
  apply (@piV_congr V ST); intros r hr.
  apply (@piV_congr V ST); intros b hb.
  f_equal; exact (@E.eqV_app V C M H (phi uParamName) A a b hA ha hb).
Qed.
Lemma refl_value_in_pinned_type : forall phi rho,
  @E.eqReflV V C M ∈ˢ interp (em_cval m) env phi rho (cv_type (toConstantVal B.eqReflRaw)).
Proof. intros; rewrite refl_type_interp; apply E.eqReflV_mem. Qed.
Lemma rec_value_in_pinned_type : forall phi rho,
  @E.eqRecV V C M H (phi uParamName) (phi B.u1Name) ∈ˢ
    interp (em_cval m) env phi rho (cv_type (toConstantVal B.eqRecRaw)).
Proof. intros; rewrite rec_type_interp; apply E.eqRecV_mem. Qed.
Lemma refl_signature_wellDenoted : forall phi rho,
  WellDenoted (em_cval m) env phi rho (cv_type (toConstantVal B.eqReflRaw)) /\
  IsTy (interp (em_cval m) env phi rho (cv_type (toConstantVal B.eqReflRaw))).
Proof.
  apply (@checked_closed_type_wellDenoted V ST reflBase env m 100).
  - apply EnvIncludes_of_members; intros ci [<-|hi]; [exact find_eq|contradiction].
  - exact refl_signature_checked.
Qed.
Lemma rec_signature_wellDenoted : forall phi rho,
  WellDenoted (em_cval m) env phi rho (cv_type (toConstantVal B.eqRecRaw)) /\
  IsTy (interp (em_cval m) env phi rho (cv_type (toConstantVal B.eqRecRaw))).
Proof.
  apply (@checked_closed_type_wellDenoted V ST recBase env m 150).
  - apply EnvIncludes_of_members; intros ci [<-|[<-|hi]]; [exact find_refl|exact find_eq|contradiction].
  - exact rec_signature_checked.
Qed.
End Values.
End EqInterpretation.
Print Assumptions EqInterpretation.rec_value_in_pinned_type.
