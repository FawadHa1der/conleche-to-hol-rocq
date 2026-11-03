(** Connection of pinned built-in syntax to its constructed values.
    These lemmas concern the actual de Bruijn signatures, not a parallel
    handwritten type assumed to be their interpretation. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Primitive SetTheory CoreBridge Omega NatModel Quotient
  Syntax Denotes Semantics BasisSyntax.
Import ListNotations.
Set Implicit Arguments.
Module BuiltinInterpretation.
Module B := BasisSyntax.
Module N := NatValues.
Section Nat.
Context {V : Type} (C : P.Ops V) (M : P.Meta V) (H : P.Laws C).
Let ST : SetTheory V := fromCore C M H.
Local Existing Instance ST.
Variable (env : Env) (cval : Name -> (Name -> nat) -> V).
Hypothesis find_nat : Env_find env natName = Some B.natRaw.
Hypothesis find_zero : Env_find env natZeroName = Some B.natZeroRaw.
Hypothesis find_succ : Env_find env natSuccName = Some B.natSuccRaw.
Hypothesis val_nat : forall psi, cval natName psi = Ordinals.omega C M.
Hypothesis val_zero : forall psi, cval natZeroName psi = P.empty C M.
Hypothesis val_succ : forall psi, cval natSuccName psi = @N.natSuccV V C M H.

Lemma app_wellDenoted : forall phi rho f a A D,
  WellDenoted cval env phi rho f -> WellDenoted cval env phi rho a ->
  interp cval env phi rho f ∈ˢ piV A D -> interp cval env phi rho a ∈ˢ A -> IsTy A ->
  WellDenoted cval env phi rho (EApp f a).
Proof.
  intros phi rho f a A D hf ha hfm ham hA; cbn [WellDenoted].
  split; [exact hf|split; [exact ha|]].
  destruct (classic_em (isPropFibres A D)) as [hp|hp].
  - exists true,A,D; rewrite (piV_true hp) in hfm; repeat split; auto; discriminate.
  - exists false,A,D; rewrite (piV_false hp) in hfm; repeat split; auto; discriminate.
Qed.
Lemma natT_interp : forall phi rho, interp cval env phi rho B.natT = Ordinals.omega C M.
Proof. intros; cbn [B.natT interp]; rewrite find_nat; apply val_nat. Qed.
Lemma natT_wellDenoted : forall phi rho, WellDenoted cval env phi rho B.natT.
Proof. intros; exists B.natRaw; split; [exact find_nat|reflexivity]. Qed.
Lemma natRecMotive_interp : forall phi rho,
  interp cval env phi rho B.natRecMotive = @N.natMotiveSpace V C M H (phi uParamName).
Proof. intros; cbn [B.natRecMotive interp]; rewrite natT_interp; reflexivity. Qed.
Lemma natRecMotive_wellDenoted : forall phi rho,
  WellDenoted cval env phi rho B.natRecMotive.
Proof.
  intros; cbn [B.natRecMotive WellDenoted]; rewrite natT_interp.
  split; [apply natT_wellDenoted|split; [apply N.IsTy_omega|]].
  split; intros; [exact I|apply IsTy_typeU].
Qed.

Lemma nat_type_interp : forall phi rho,
  interp cval env phi rho (cv_type (toConstantVal B.natRaw)) = typeU 1.
Proof. reflexivity. Qed.
Lemma natZero_type_interp : forall phi rho,
  interp cval env phi rho (cv_type (toConstantVal B.natZeroRaw)) = Ordinals.omega C M.
Proof.
  intros; cbn [B.natZeroRaw B.natT toConstantVal cv_type interp].
  rewrite find_nat; apply val_nat.
Qed.
Lemma natSucc_type_interp : forall phi rho,
  interp cval env phi rho (cv_type (toConstantVal B.natSuccRaw)) =
    piV (Ordinals.omega C M) (fun _ => Ordinals.omega C M).
Proof.
  intros; cbn [B.natSuccRaw B.natT toConstantVal cv_type interp].
  rewrite find_nat, !val_nat; reflexivity.
Qed.
Lemma natRec_type_interp : forall phi rho,
  interp cval env phi rho (cv_type (toConstantVal B.natRecRaw)) = @N.natRecType V C M H (phi uParamName).
Proof.
  intros phi rho; cbn [B.natRecRaw B.natRecMotive B.natRecSucc B.natT
    B.u toConstantVal cv_type interp Level_eval push].
  rewrite find_nat, find_zero, find_succ, !val_nat, !val_zero, !val_succ.
  unfold N.natRecType, N.natMotiveSpace, N.natStepSpace.
  apply (@piV_congr V ST); intros motive hm.
  apply (@piV_congr V ST); intros z hz.
  assert (he : piV (Ordinals.omega C M)
      (fun n => piV (app motive n) (fun _ => app motive (app (@N.natSuccV V C M H) n))) =
    piV (Ordinals.omega C M)
      (fun n => piV (app motive n) (fun _ => app motive (Ordinals.vsucc C n)))).
  { apply (@piV_congr V ST); intros n hn.
    apply (@piV_congr V ST); intros ih hih.
    f_equal. exact (@N.natSuccV_app V C M H n hn). }
  rewrite he; reflexivity.
Qed.
Theorem natRec_value_in_pinned_type : forall phi rho,
  @N.natRecV V C M H (phi uParamName) ∈ˢ interp cval env phi rho (cv_type (toConstantVal B.natRecRaw)).
Proof. intros; rewrite natRec_type_interp; apply N.natRecV_mem. Qed.
Theorem natSucc_value_in_pinned_type : forall phi rho,
  @N.natSuccV V C M H ∈ˢ interp cval env phi rho (cv_type (toConstantVal B.natSuccRaw)).
Proof. intros; rewrite natSucc_type_interp; apply N.natSuccV_mem. Qed.
Theorem natZero_value_in_pinned_type : forall phi rho,
  P.empty C M ∈ˢ interp cval env phi rho (cv_type (toConstantVal B.natZeroRaw)).
Proof. intros; rewrite natZero_type_interp; apply (Ordinals.empty_mem_omega M H). Qed.

Lemma natRecSucc_interp : forall phi rho,
  interp cval env phi rho B.natRecSucc = @N.natStepSpace V C M H (rho 1).
Proof.
  intros phi rho; cbn [B.natRecSucc interp push]. rewrite natT_interp.
  unfold N.natStepSpace; apply (@piV_congr V ST); intros n hn.
  apply (@piV_congr V ST); intros ih hih.
  rewrite find_succ, val_succ. f_equal. exact (@N.natSuccV_app V C M H n hn).
Qed.
Lemma natRecSucc_wellDenoted : forall phi rho,
  rho 1 ∈ˢ @N.natMotiveSpace V C M H (phi uParamName) ->
  WellDenoted cval env phi rho B.natRecSucc.
Proof.
  intros phi rho hm; cbn [B.natRecSucc WellDenoted]; rewrite natT_interp.
  split; [apply natT_wellDenoted|split; [apply N.IsTy_omega|]].
  split; [intros n hn|intros; apply IsTy_piV].
  split.
  - apply (@app_wellDenoted phi (push n rho) (EBVar 2) (EBVar 0)
      (Ordinals.omega C M) (fun _ => typeU (phi uParamName))).
    + exact I.
    + exact I.
    + exact hm.
    + exact hn.
    + apply N.IsTy_omega.
  - cbn [interp push]. split.
    + exact (@IsTy_of_mem_typeU V ST _ _ (@N.natMotive_apply V C M H _ _ _ hm hn)).
    + split.
      * intros ih hih.
        apply (@app_wellDenoted phi (push ih (push n rho)) (EBVar 3)
          (EApp (EConst natSuccName []) (EBVar 1))
          (Ordinals.omega C M) (fun _ => typeU (phi uParamName))).
        -- exact I.
        -- apply (@app_wellDenoted phi (push ih (push n rho)) (EConst natSuccName []) (EBVar 1)
             (Ordinals.omega C M) (fun _ => Ordinals.omega C M)).
           ++ exists B.natSuccRaw; split; [exact find_succ|reflexivity].
           ++ exact I.
           ++ cbn [interp]; rewrite find_succ, val_succ; apply N.natSuccV_mem.
           ++ exact hn.
           ++ apply N.IsTy_omega.
        -- exact hm.
        -- cbn [interp push]; rewrite find_succ, val_succ.
           exact (@app_mem_piV V ST _ _ _ _ (@N.natSuccV_mem V C M H) hn).
        -- apply N.IsTy_omega.
      * intros ih hih; cbn [interp push]; rewrite find_succ, val_succ.
        apply (@IsTy_of_mem_typeU V ST (phi uParamName)).
        apply (@N.natMotive_apply V C M H); [exact hm|].
        exact (@app_mem_piV V ST _ _ _ _ (@N.natSuccV_mem V C M H) hn).
Qed.
Theorem natRec_type_wellDenoted : forall phi rho,
  WellDenoted cval env phi rho (cv_type (toConstantVal B.natRecRaw)).
Proof.
  intros phi rho; change (WellDenoted cval env phi rho
    (EForall B.natRecMotive (EForall (EApp (EBVar 0) (EConst natZeroName []))
      (EForall B.natRecSucc (EForall B.natT (EApp (EBVar 3) (EBVar 0))))))).
  split; [apply natRecMotive_wellDenoted|]. split.
  - rewrite natRecMotive_interp; apply IsTy_piV.
  - split; [intros motive hm|intros; apply IsTy_piV].
    rewrite natRecMotive_interp in hm. split.
    + apply (@app_wellDenoted phi (push motive rho) (EBVar 0) (EConst natZeroName [])
        (Ordinals.omega C M) (fun _ => typeU (phi uParamName))).
      * exact I.
      * exists B.natZeroRaw; split; [exact find_zero|reflexivity].
      * exact hm.
      * cbn [interp]; rewrite find_zero, val_zero; apply (Ordinals.empty_mem_omega M H).
      * apply N.IsTy_omega.
    + split.
      * cbn [interp push]; rewrite find_zero, val_zero.
        apply (@IsTy_of_mem_typeU V ST (phi uParamName)).
        apply (@N.natMotive_apply V C M H); [exact hm|apply (Ordinals.empty_mem_omega M H)].
      * split; [intros z hz|intros; apply IsTy_piV]. split.
        -- apply natRecSucc_wellDenoted; exact hm.
        -- split; [rewrite natRecSucc_interp; apply IsTy_piV|].
           split; [intros s hs|intros; apply IsTy_piV]. split.
           ++ apply natT_wellDenoted.
           ++ split; [rewrite natT_interp; apply N.IsTy_omega|]. split.
              ** intros n hn; rewrite natT_interp in hn.
                 apply (@app_wellDenoted phi (push n (push s (push z (push motive rho))))
                   (EBVar 3) (EBVar 0) (Ordinals.omega C M) (fun _ => typeU (phi uParamName))).
                 --- exact I.
                 --- exact I.
                 --- exact hm.
                 --- exact hn.
                 --- apply N.IsTy_omega.
              ** intros n hn; rewrite natT_interp in hn; cbn [interp push].
                 exact (@IsTy_of_mem_typeU V ST _ _ (@N.natMotive_apply V C M H _ _ _ hm hn)).
Qed.
End Nat.
End BuiltinInterpretation.
Print Assumptions BuiltinInterpretation.natRec_value_in_pinned_type.
Print Assumptions BuiltinInterpretation.natRec_type_wellDenoted.
