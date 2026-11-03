(** Type the actual source structural recurrence equations using the
    installation pins. The context is the two opened Nat variables. *)
From Stdlib Require Import Lists.List Bool.Bool micromega.Lia.
From ConLeche Require Import Syntax Semantics Kernel CoreLiterals CoreNative
  LiteralSound NatOperationChecks SourceNative NatOperationTyping OpenTyping
  NatEquationContext.
Import ListNotations.
Unset Implicit Arguments.
Module NatEquationTyping.
Import CoreLiterals CoreNative NatOperationChecks OpenTyping NatEquationContext.
Definition boolTy := EConst boolName [].
Definition pinnedTy c := if Name_eqb c natPredName then EForall natTy natTy
  else EForall natTy (EForall natTy (SourceNative.binaryCod c)).
Lemma pinned_decl : forall env c, natOpStoredOk env c=true ->
  LiteralSound.MonoDecl env c (pinnedTy c).
Proof.
  intros env c hp; unfold natOpStoredOk in hp.
  destruct (Env_find env c) as [ci|] eqn:hfind; [|discriminate].
  destruct ci as [cv|cv value hint|cv|cv caps|cv np nf|cv major prefix rules]; try discriminate.
  apply andb_true_iff in hp as [hl ht]; destruct (cv_lparams cv) eqn:hparams; [|discriminate].
  exists (CIDefn cv value hint); split; [exact hfind|split; [exact hparams|]].
  cbn [toConstantVal]; unfold natOpTyPinned in ht; unfold pinnedTy.
  destruct (Name_eqb c natPredName) eqn:hpred.
  - apply Name_eqb_eq in hpred; subst c.
    destruct (cv_type cv); try discriminate; apply andb_true_iff in ht as [ha hb].
    apply eqExpr_true in ha; change (eqExpr e2 natTy=true) in hb; apply eqExpr_true in hb; subst; reflexivity.
  - destruct (cv_type cv); try discriminate; destruct e2; try discriminate.
    apply andb_true_iff in ht as [hd hc]; apply andb_true_iff in hd as [ha hb].
    apply eqExpr_true in ha,hb; subst e1 e2_1.
    unfold natOpCod in hc; unfold SourceNative.binaryCod.
    destruct (Name_eqb c natBeqName || Name_eqb c natBleName).
    + apply andb_true_iff in hc as [hc _]; apply eqExpr_true in hc; subst; reflexivity.
    + apply eqExpr_true in hc; subst; reflexivity.
Qed.
Lemma unary : forall env g c a t,
  LiteralSound.MonoDecl env c (EForall natTy (EConst t [])) ->
  Infer env g a natTy -> Infer env g (app1 c a) (EConst t []).
Proof.
  intros env g c a t hc ha.
  change (Infer env g (EApp (EConst c []) a) (inst0 (EConst t []) a)).
  apply LiteralSound.infer_apply with (A:=natTy); [apply LiteralSound.infer_mono; [exact hc|reflexivity]|exact ha].
Qed.
Lemma binary : forall env g c a b t,
  LiteralSound.MonoDecl env c (EForall natTy (EForall natTy (EConst t []))) ->
  Infer env g a natTy -> Infer env g b natTy -> Infer env g (app2 c a b) (EConst t []).
Proof.
  intros env g c a b t hc ha hb.
  change (Infer env g (EApp (EApp (EConst c []) a) b) (inst0 (EConst t []) b)).
  apply LiteralSound.infer_apply with (A:=natTy); [|exact hb].
  change (Infer env g (EApp (EConst c []) a) (inst0 (EForall natTy (EConst t [])) a)).
  apply LiteralSound.infer_apply with (A:=natTy); [apply LiteralSound.infer_mono; [exact hc|reflexivity]|exact ha].
Qed.
Lemma variable0 : forall env, Infer env gamma (EBVar 1) natTy.
Proof. intro env; change (Infer env gamma (EBVar 1) (liftN 2 0 natTy)); apply Infer_bvar; reflexivity. Qed.
Lemma variable1 : forall env, Infer env gamma (EBVar 0) natTy.
Proof. intro env; change (Infer env gamma (EBVar 0) (liftN 1 0 natTy)); apply Infer_bvar; reflexivity. Qed.
Definition EquationTyped env ab := exists t,
  Infer env gamma (readAt 2 (fst ab)) (EConst t []) /\
  Infer env gamma (readAt 2 (snd ab)) (EConst t []).
Ltac solve_term :=
  first [apply variable0 | apply variable1 |
    apply LiteralSound.infer_mono; [assumption|reflexivity] |
    apply binary; [assumption|solve_term|solve_term] |
    apply unary; [assumption|solve_term]].
Theorem equations : forall env c,
  Name_mem c natOpNames=true -> natOpGuard env c=true ->
  forallb (natOpStoredOk env) (natOpDeps c)=true ->
  Forall (EquationTyped env) (natOpEquations 0 c).
Proof.
  intros env c hc hg hp.
  assert (self : natOpStoredOk env c=true).
  { apply forallb_forall with (x:=c) in hp; [exact hp|apply structural_self_dependency; exact hc]. }
  pose proof (pinned_decl env c self) as hop.
  unfold natOpGuard in hg; apply andb_true_iff in hg as [hg hbool]; apply andb_true_iff in hg as [hn hdeps].
  destruct (LiteralSound.nat_guard env hn) as [hNat [hzero hsucc]].
  assert (dep : forall n, In n (natOpDeps c) -> LiteralSound.MonoDecl env n (pinnedTy n)).
  { intros n hi; apply pinned_decl; apply forallb_forall with (x:=n) in hp; assumption. }
  unfold natOpNames in hc; cbn [Name_mem] in hc.
  repeat (apply orb_true_iff in hc; destruct hc as [hc|hc]); try discriminate;
    apply Name_eqb_eq in hc; subst c.
  - change (LiteralSound.MonoDecl env natPredName (EForall natTy natTy)) in hop.
    change (Forall (EquationTyped env)
      [(app1 natPredName (EConst natZeroName []),EConst natZeroName []);
       (app1 natPredName (app1 natSuccName (EFVar 0 natTy)),EFVar 0 natTy)]).
    repeat constructor; unfold EquationTyped; exists natName; cbn [fst snd readAt closeN app1 app2]; split; solve_term.
  - change (LiteralSound.MonoDecl env natAddName (EForall natTy (EForall natTy natTy))) in hop.
    change (Forall (EquationTyped env)
      [(app2 natAddName (EFVar 0 natTy) (EConst natZeroName []),EFVar 0 natTy);
       (app2 natAddName (EFVar 0 natTy) (app1 natSuccName (EFVar 1 natTy)),app1 natSuccName (app2 natAddName (EFVar 0 natTy) (EFVar 1 natTy))) ]).
    repeat constructor; unfold EquationTyped; exists natName; cbn [fst snd readAt closeN app1 app2]; split; solve_term.
  - pose proof (dep natPredName (or_introl eq_refl)) as hpred.
    change (LiteralSound.MonoDecl env natPredName (EForall natTy natTy)) in hpred.
    change (LiteralSound.MonoDecl env natSubName (EForall natTy (EForall natTy natTy))) in hop.
    change (Forall (EquationTyped env)
      [(app2 natSubName (EFVar 0 natTy) (EConst natZeroName []),EFVar 0 natTy);
       (app2 natSubName (EFVar 0 natTy) (app1 natSuccName (EFVar 1 natTy)),app1 natPredName (app2 natSubName (EFVar 0 natTy) (EFVar 1 natTy))) ]).
    repeat constructor; unfold EquationTyped; exists natName; cbn [fst snd readAt closeN app1 app2]; split; solve_term.
  - pose proof (dep natAddName (or_introl eq_refl)) as hadd.
    change (LiteralSound.MonoDecl env natAddName (EForall natTy (EForall natTy natTy))) in hadd.
    change (LiteralSound.MonoDecl env natMulName (EForall natTy (EForall natTy natTy))) in hop.
    change (Forall (EquationTyped env)
      [(app2 natMulName (EFVar 0 natTy) (EConst natZeroName []),EConst natZeroName []);
       (app2 natMulName (EFVar 0 natTy) (app1 natSuccName (EFVar 1 natTy)),app2 natAddName (app2 natMulName (EFVar 0 natTy) (EFVar 1 natTy)) (EFVar 0 natTy)) ]).
    repeat constructor; unfold EquationTyped; exists natName; cbn [fst snd readAt closeN app1 app2]; split; solve_term.
  - pose proof (dep natMulName (or_intror (or_introl eq_refl))) as hmul.
    change (LiteralSound.MonoDecl env natMulName (EForall natTy (EForall natTy natTy))) in hmul.
    change (LiteralSound.MonoDecl env natPowName (EForall natTy (EForall natTy natTy))) in hop.
    change (Forall (EquationTyped env)
      [(app2 natPowName (EFVar 0 natTy) (EConst natZeroName []),app1 natSuccName (EConst natZeroName []));
       (app2 natPowName (EFVar 0 natTy) (app1 natSuccName (EFVar 1 natTy)),app2 natMulName (app2 natPowName (EFVar 0 natTy) (EFVar 1 natTy)) (EFVar 0 natTy)) ]).
    repeat constructor; unfold EquationTyped; exists natName; cbn [fst snd readAt closeN app1 app2]; split; solve_term.
  - change (LiteralSound.MonoDecl env natBeqName (EForall natTy (EForall natTy boolTy))) in hop.
    change (monoConstType (Env_find env boolTrueName) boolTy && monoConstType (Env_find env boolFalseName) boolTy=true) in hbool.
    apply andb_true_iff in hbool as [htrue hfalse]; apply LiteralSound.mono_guard in htrue,hfalse.
    change (Forall (EquationTyped env)
      [(app2 natBeqName (EConst natZeroName []) (EConst natZeroName []),EConst boolTrueName []);
       (app2 natBeqName (EConst natZeroName []) (app1 natSuccName (EFVar 1 natTy)),EConst boolFalseName []);
       (app2 natBeqName (app1 natSuccName (EFVar 0 natTy)) (EConst natZeroName []),EConst boolFalseName []);
       (app2 natBeqName (app1 natSuccName (EFVar 0 natTy)) (app1 natSuccName (EFVar 1 natTy)),app2 natBeqName (EFVar 0 natTy) (EFVar 1 natTy)) ]).
    repeat constructor; unfold EquationTyped; exists boolName; cbn [fst snd readAt closeN app1 app2]; split; solve_term.
  - change (LiteralSound.MonoDecl env natBleName (EForall natTy (EForall natTy boolTy))) in hop.
    change (monoConstType (Env_find env boolTrueName) boolTy && monoConstType (Env_find env boolFalseName) boolTy=true) in hbool.
    apply andb_true_iff in hbool as [htrue hfalse]; apply LiteralSound.mono_guard in htrue,hfalse.
    change (Forall (EquationTyped env)
      [(app2 natBleName (EConst natZeroName []) (EFVar 1 natTy),EConst boolTrueName []);
       (app2 natBleName (app1 natSuccName (EFVar 0 natTy)) (EConst natZeroName []),EConst boolFalseName []);
       (app2 natBleName (app1 natSuccName (EFVar 0 natTy)) (app1 natSuccName (EFVar 1 natTy)),app2 natBleName (EFVar 0 natTy) (EFVar 1 natTy)) ]).
    repeat constructor; unfold EquationTyped; exists boolName; cbn [fst snd readAt closeN app1 app2]; split; solve_term.
Qed.
End NatEquationTyping.
Print Assumptions NatEquationTyping.pinned_decl.
Print Assumptions NatEquationTyping.equations.
