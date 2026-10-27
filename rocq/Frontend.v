(** * Frontend.v: Executable Checker, Two-Phase Declaration Fold, and Frontend Pipeline
    Ported from:
    - ConLeche/Kernel/Checker.lean
    - ConLeche/Kernel/CheckDecl.lean
    - ConLeche/Cached/Installed.lean
    - ConLeche/Frontend/Prepare.lean
    - ConLeche/Accepts.lean
*)

From Stdlib Require Import Arith.PeanoNat.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Lists.List.
From Stdlib Require Import micromega.Lia.
From ConLeche Require Import SetTheory.
From ConLeche Require Import Syntax.
From ConLeche Require Import Denotes.
From ConLeche Require Import Semantics.
From ConLeche Require Import Kernel.

Import ListNotations.

(** ** 1. Executable Weak-Head Normal Form (`whnf`) and Soundness *)

Fixpoint whnf (fuel : nat) (env : Env) (e : Expr) : Expr :=
  match fuel with
  | 0 => e
  | S fuel' =>
    match e with
    | ELet _ v b => whnf fuel' env (inst0 b v)
    | EConst c ls =>
      match Env_find env c with
      | Some ci =>
        match const_value ci with
        | Some v =>
          if Nat.eqb (length ls) (length (cv_lparams (toConstantVal ci)))
          then whnf fuel' env (instL (cv_lparams (toConstantVal ci)) ls v)
          else e
        | None => e
        end
      | None => e
      end
    | EApp f a =>
      match whnf fuel' env f with
      | ELam _ b => whnf fuel' env (inst0 b a)
      | f' => EApp f' a
      end
    | _ => e
    end
  end.

Theorem whnf_sound : forall (fuel : nat) (env : Env) (Gamma : list Expr) (e : Expr),
  Red env Gamma e (whnf fuel env e).
Proof.
  induction fuel as [| fuel' IH]; intros env Gamma e; simpl.
  - apply Red_refl.
  - destruct e as [i | idx ty | u | c ls | f a | ty b | ty b | ty v b | l | s i sub];
      try apply Red_refl.
    + (* EConst *)
      destruct (Env_find env c) as [ci |] eqn:Hfind; [| apply Red_refl].
      destruct (const_value ci) as [v |] eqn:Hval; [| apply Red_refl].
      destruct (Nat.eqb (length ls) (length (cv_lparams (toConstantVal ci)))) eqn:Hlen;
        [| apply Red_refl].
      apply Nat.eqb_eq in Hlen.
      eapply Red_trans.
      * eapply Red_delta; [exact Hfind | exact Hval | exact Hlen].
      * apply IH.
    + (* EApp *)
      pose proof (IH env Gamma f) as Hredf.
      destruct (whnf fuel' env f) eqn:Hwf;
        try (apply Red_appFn; exact Hredf).
      (* ELam case *)
      eapply Red_trans.
      * apply Red_appFn. exact Hredf.
      * eapply Red_trans; [apply Red_beta | apply IH].
    + (* ELet *)
      eapply Red_trans; [apply Red_zeta | apply IH].
Qed.

(** ** 2. Executable Type Inference (`inferType`) and Definitional Equality (`isDefEq`) *)

Fixpoint inferType (fuel : nat) (env : Env) (Gamma : list Expr) (e : Expr) : option Expr :=
  match fuel with
  | 0 => None
  | S fuel' =>
    match e with
    | EBVar i =>
      match nth_error Gamma i with
      | Some A => Some (liftN (S i) 0 A)
      | None => None
      end
    | ESort u => Some (ESort (LSucc u))
    | EConst c ls =>
      match Env_find env c with
      | Some ci =>
        if Nat.eqb (length ls) (length (cv_lparams (toConstantVal ci)))
        then Some (instL (cv_lparams (toConstantVal ci)) ls (cv_type (toConstantVal ci)))
        else None
      | None => None
      end
    | EApp f a =>
      match inferType fuel' env Gamma f with
      | Some tf =>
        match whnf fuel' env tf with
        | EForall A B =>
          match inferType fuel' env Gamma a with
          | Some ta =>
            if isDefEq fuel' env Gamma ta A then Some (inst0 B a) else None
          | None => None
          end
        | _ => None
        end
      | None => None
      end
    | ELam A b =>
      match inferType fuel' env Gamma A with
      | Some s =>
        match whnf fuel' env s with
        | ESort _ =>
          match inferType fuel' env (A :: Gamma) b with
          | Some bt => Some (EForall A bt)
          | None => None
          end
        | _ => None
        end
      | None => None
      end
    | EForall A B =>
      match inferType fuel' env Gamma A with
      | Some s =>
        match whnf fuel' env s with
        | ESort u =>
          match inferType fuel' env (A :: Gamma) B with
          | Some t =>
            match whnf fuel' env t with
            | ESort v => Some (ESort (LIMax u v))
            | _ => None
            end
          | None => None
          end
        | _ => None
        end
      | None => None
      end
    | ELet T v b =>
      match inferType fuel' env Gamma T with
      | Some s =>
        match whnf fuel' env s with
        | ESort _ =>
          match inferType fuel' env Gamma v with
          | Some tv =>
            if isDefEq fuel' env Gamma tv T
            then inferType fuel' env Gamma (inst0 b v)
            else None
          | None => None
          end
        | _ => None
        end
      | None => None
      end
    | _ => None
    end
  end

with isDefEq (fuel : nat) (env : Env) (Gamma : list Expr) (a b : Expr) : bool :=
  match fuel with
  | 0 => false
  | S fuel' =>
    match whnf fuel' env a, whnf fuel' env b with
    | EBVar i, EBVar j => Nat.eqb i j
    | ESort u, ESort v => Level_isEquiv u v
    | EConst c1 ls1, EConst c2 ls2 => Name_eqb c1 c2 && Level_isEquivList ls1 ls2
    | EApp f1 a1, EApp f2 a2 =>
      isDefEq fuel' env Gamma f1 f2 && isDefEq fuel' env Gamma a1 a2
    | EForall A1 B1, EForall A2 B2 =>
      isDefEq fuel' env Gamma A1 A2 && isDefEq fuel' env (A2 :: Gamma) B1 B2
    | ELam A1 b1, ELam A2 b2 =>
      if isDefEq fuel' env Gamma A1 A2 && isDefEq fuel' env (A2 :: Gamma) b1 b2 then
        if negb (usesVar 0 b1) && negb (usesVar 0 b2) then true
        else match inferType fuel' env (A2 :: Gamma) b1, inferType fuel' env (A2 :: Gamma) b2 with
             | Some t1, Some t2 => isDefEq fuel' env (A2 :: Gamma) t1 t2
             | _, _ => false
             end
      else false
    | _, _ => false
    end
  end.

Theorem inferType_isDefEq_sound : forall (fuel : nat) (env : Env),
  (forall (Gamma : list Expr) (e T : Expr),
    inferType fuel env Gamma e = Some T -> Infer env Gamma e T) /\
  (forall (Gamma : list Expr) (a b : Expr),
    isDefEq fuel env Gamma a b = true -> DefEq env Gamma a b).
Proof.
  induction fuel as [| fuel' IH]; intro env.
  - split; intros; simpl in *; discriminate.
  - destruct (IH env) as [IHinf IHdef].
    split.
    + intros Gamma e T H. simpl in H.
      destruct e as [i | idx ty | u | c ls | f a | A b | A B | T0 v b | l | s i sub];
        try discriminate.
      * (* EBVar *)
        destruct (nth_error Gamma i) as [A |] eqn:Hnth; [| discriminate].
        inversion H; subst T.
        apply Infer_bvar. exact Hnth.
      * (* ESort *)
        inversion H; subst T.
        apply Infer_sort.
      * (* EConst *)
        destruct (Env_find env c) as [ci |] eqn:Hfind; [| discriminate].
        destruct (Nat.eqb (length ls) (length (cv_lparams (toConstantVal ci)))) eqn:Hlen;
          [| discriminate].
        inversion H; subst T.
        apply Nat.eqb_eq in Hlen.
        eapply Infer_const; [exact Hfind | exact Hlen].
      * (* EApp *)
        destruct (inferType fuel' env Gamma f) as [tf |] eqn:Hf; [| discriminate].
        destruct (whnf fuel' env tf) eqn:Hwtf; try discriminate.
        destruct (inferType fuel' env Gamma a) as [ta |] eqn:Ha; [| discriminate].
        destruct (isDefEq fuel' env Gamma ta e1) eqn:Hdef; [| discriminate].
        inversion H; subst T.
        pose proof (whnf_sound fuel' env Gamma tf) as Hred.
        rewrite Hwtf in Hred.
        eapply Infer_app.
        -- apply IHinf. exact Hf.
        -- exact Hred.
        -- apply IHinf. exact Ha.
        -- apply IHdef. exact Hdef.
      * (* ELam *)
        destruct (inferType fuel' env Gamma A) as [s |] eqn:HA; [| discriminate].
        destruct (whnf fuel' env s) eqn:Hws; try discriminate.
        destruct (inferType fuel' env (A :: Gamma) b) as [bt |] eqn:Hb; [| discriminate].
        inversion H; subst T.
        pose proof (whnf_sound fuel' env Gamma s) as Hred.
        rewrite Hws in Hred.
        eapply Infer_lam.
        -- apply IHinf. exact HA.
        -- exact Hred.
        -- apply IHinf. exact Hb.
      * (* EForall *)
        destruct (inferType fuel' env Gamma A) as [s |] eqn:HA; [| discriminate].
        destruct (whnf fuel' env s) eqn:Hws; try discriminate.
        destruct (inferType fuel' env (A :: Gamma) B) as [t |] eqn:HB; [| discriminate].
        destruct (whnf fuel' env t) eqn:Hwt; try discriminate.
        inversion H; subst T.
        pose proof (whnf_sound fuel' env Gamma s) as Hreds.
        rewrite Hws in Hreds.
        pose proof (whnf_sound fuel' env (A :: Gamma) t) as Hredt.
        rewrite Hwt in Hredt.
        eapply Infer_pi.
        -- apply IHinf. exact HA.
        -- exact Hreds.
        -- apply IHinf. exact HB.
        -- exact Hredt.
      * (* ELet *)
        destruct (inferType fuel' env Gamma T0) as [s |] eqn:HT0; [| discriminate].
        destruct (whnf fuel' env s) eqn:Hws; try discriminate.
        destruct (inferType fuel' env Gamma v) as [tv |] eqn:Hv; [| discriminate].
        destruct (isDefEq fuel' env Gamma tv T0) eqn:Hdef; [| discriminate].
        pose proof (whnf_sound fuel' env Gamma s) as Hreds.
        rewrite Hws in Hreds.
        eapply Infer_letE.
        -- apply IHinf. exact HT0.
        -- exact Hreds.
        -- apply IHinf. exact Hv.
        -- apply IHdef. exact Hdef.
        -- apply IHinf. exact H.
    + intros Gamma a b H. simpl in H.
      eapply DefEq_redLR; [apply (whnf_sound fuel' env Gamma a) | apply (whnf_sound fuel' env Gamma b) |].
      destruct (whnf fuel' env a), (whnf fuel' env b); try discriminate.
      * (* EBVar *)
        apply Nat.eqb_eq in H. subst. apply DefEq_refl.
      * (* ESort *)
        apply DefEq_sort. exact H.
      * (* EConst *)
        apply andb_true_iff in H as [Hc Hls].
        apply Name_eqb_eq in Hc. subst.
        apply DefEq_const. exact Hls.
      * (* EApp *)
        apply andb_true_iff in H as [Hf Ha].
        apply DefEq_app; [apply IHdef; exact Hf | apply IHdef; exact Ha].
      * (* ELam *)
        destruct (isDefEq fuel' env Gamma e1 e3 && isDefEq fuel' env (e3 :: Gamma) e2 e4) eqn:HAB;
          [| discriminate].
        apply andb_true_iff in HAB as [HA Hb].
        destruct (negb (usesVar 0 e2) && negb (usesVar 0 e4)) eqn:Hconst.
        -- apply andb_true_iff in Hconst as [Hc1 Hc2].
           apply negb_true_iff in Hc1. apply negb_true_iff in Hc2.
           apply DefEq_lamConst; [apply IHdef; exact HA | apply IHdef; exact Hb | exact Hc1 | exact Hc2].
        -- destruct (inferType fuel' env (e3 :: Gamma) e2) as [t1 |] eqn:Ht1; [| discriminate].
           destruct (inferType fuel' env (e3 :: Gamma) e4) as [t2 |] eqn:Ht2; [| discriminate].
           eapply DefEq_lam.
           ++ apply IHdef. exact HA.
           ++ apply IHdef. exact Hb.
           ++ apply IHinf. exact Ht1.
           ++ apply IHinf. exact Ht2.
           ++ apply IHdef. exact H.
      * (* EForall *)
        apply andb_true_iff in H as [HA HB].
        apply DefEq_pi; [apply IHdef; exact HA | apply IHdef; exact HB].
Qed.

Theorem inferType_sound : forall (fuel : nat) (env : Env) (Gamma : list Expr) (e T : Expr),
  inferType fuel env Gamma e = Some T -> Infer env Gamma e T.
Proof.
  intros fuel env. exact (proj1 (inferType_isDefEq_sound fuel env)).
Qed.

Theorem isDefEq_sound : forall (fuel : nat) (env : Env) (Gamma : list Expr) (a b : Expr),
  isDefEq fuel env Gamma a b = true -> DefEq env Gamma a b.
Proof.
  intros fuel env. exact (proj2 (inferType_isDefEq_sound fuel env)).
Qed.

(** ** 3. Pinned Basis Constants and Kernel Errors *)

Inductive KernelError : Type :=
  | ErrAlreadyDeclared : Name -> KernelError
  | ErrReservedName    : Name -> KernelError
  | ErrTypeMismatch    : Name -> KernelError
  | ErrNotAType        : Name -> KernelError
  | ErrIllFormedDecl   : Name -> KernelError
  | ErrUnsupported     : KernelError
  | ErrParseError      : KernelError.

Definition defaultCaps : IndCaps :=
  mkIndCaps false NAnon 0 0 false 0 false.

Definition falseCI : ConstantInfo :=
  CIInd (mkConstantVal falseName [] (ESort LZero)) defaultCaps.

Definition emptyCI : ConstantInfo :=
  CIInd (mkConstantVal emptyName [] (ESort (LSucc LZero))) defaultCaps.

Definition eqType : Expr :=
  EForall (ESort (LParam uParamName))
    (EForall (EBVar 0)
      (EForall (EBVar 1) (ESort LZero))).

Definition eqCI : ConstantInfo :=
  CIInd (mkConstantVal eqName [uParamName] eqType) defaultCaps.

Definition isReservedBasisName (n : Name) : bool :=
  Name_eqb n falseName || Name_eqb n emptyName || Name_eqb n eqName.

Theorem isReservedBasisName_false_iff : forall n : Name,
  isReservedBasisName n = false <->
  (n <> falseName /\ n <> emptyName /\ n <> eqName).
Proof.
  intro n. unfold isReservedBasisName.
  rewrite !orb_false_iff, !Name_eqb_neq. tauto.
Qed.

(** Default fuel for kernel typechecking *)
Definition defaultFuel : nat := 1000.

(** Check that `T` is a closed type (infers a sort) and `v` is a closed term of type `T` *)
Definition checkClosedTypeAndVal (fuel : nat) (env : Env) (T v : Expr) : bool :=
  looseBVarsBounded 0 T &&
  looseBVarsBounded 0 v &&
  match inferType fuel env [] T with
  | Some s =>
    match whnf fuel env s with
    | ESort _ =>
      match inferType fuel env [] v with
      | Some tv => isDefEq fuel env [] tv T
      | None => false
      end
    | _ => false
    end
  | None => false
  end.

Theorem checkClosedTypeAndVal_sound : forall (fuel : nat) (env : Env) (T v : Expr),
  checkClosedTypeAndVal fuel env T v = true ->
  looseBVarsBounded 0 T = true /\
  looseBVarsBounded 0 v = true /\
  exists (s tv : Expr) (u : Level),
    Infer env [] T s /\
    Red env [] s (ESort u) /\
    Infer env [] v tv /\
    DefEq env [] tv T.
Proof.
  intros fuel env T v H.
  unfold checkClosedTypeAndVal in H.
  apply andb_true_iff in H as [H12 H3].
  apply andb_true_iff in H12 as [HT0 Hv0].
  destruct (inferType fuel env [] T) as [s |] eqn:Hs; [| discriminate].
  destruct (whnf fuel env s) eqn:Hws; try discriminate.
  destruct (inferType fuel env [] v) as [tv |] eqn:Htv; [| discriminate].
  split; [exact HT0 | split; [exact Hv0 |]].
  exists s, tv, l.
  pose proof (whnf_sound fuel env [] s) as Hreds.
  rewrite Hws in Hreds.
  refine (conj (inferType_sound fuel env [] T s Hs)
         (conj Hreds
         (conj (inferType_sound fuel env [] v tv Htv)
               (isDefEq_sound fuel env [] tv T H3)))).
Qed.

(** ** 4. Pure Single-Pass Declaration Checker (`checkDecl`, `checkDeclsPure`) *)

Definition checkDecl (fuel : nat) (mode : CheckMode) (env : Env) (d : Declaration) :
    KernelError + Env :=
  if negb (verifiedChecks mode) then inl ErrUnsupported
  else
    match d with
    | DeclBasis BasisFalse =>
      match Env_find env falseName with
      | Some _ => inl (ErrAlreadyDeclared falseName)
      | None => inr (mkEnv (falseCI :: env_consts env) (env_tables env))
      end
    | DeclBasis BasisEmpty =>
      match Env_find env emptyName with
      | Some _ => inl (ErrAlreadyDeclared emptyName)
      | None => inr (mkEnv (emptyCI :: env_consts env) (env_tables env))
      end
    | DeclBasis BasisEq =>
      match Env_find env eqName with
      | Some _ => inl (ErrAlreadyDeclared eqName)
      | None => inr (mkEnv (eqCI :: env_consts env) (env_tables env))
      end
    | DeclThm cv val =>
      if isReservedBasisName (cv_name cv) then inl (ErrReservedName (cv_name cv))
      else match Env_find env (cv_name cv) with
           | Some _ => inl (ErrAlreadyDeclared (cv_name cv))
           | None =>
             if checkClosedTypeAndVal fuel env (cv_type cv) val
             then inr (mkEnv (CIThm cv :: env_consts env) (env_tables env))
             else inl (ErrTypeMismatch (cv_name cv))
           end
    | DeclDefn cv val hint =>
      if isReservedBasisName (cv_name cv) then inl (ErrReservedName (cv_name cv))
      else match Env_find env (cv_name cv) with
           | Some _ => inl (ErrAlreadyDeclared (cv_name cv))
           | None =>
             if checkClosedTypeAndVal fuel env (cv_type cv) val
             then inr (mkEnv (CIDefn cv val hint :: env_consts env) (env_tables env))
             else inl (ErrTypeMismatch (cv_name cv))
           end
    | DeclOpaque cv val =>
      if isReservedBasisName (cv_name cv) then inl (ErrReservedName (cv_name cv))
      else match Env_find env (cv_name cv) with
           | Some _ => inl (ErrAlreadyDeclared (cv_name cv))
           | None =>
             if checkClosedTypeAndVal fuel env (cv_type cv) val
             then inr (mkEnv (CIAxiom cv :: env_consts env) (env_tables env))
             else inl (ErrTypeMismatch (cv_name cv))
           end
    | _ => inl ErrUnsupported
    end.

Fixpoint checkDeclsPure_go (fuel : nat) (mode : CheckMode) (env : Env)
    (ds : list Declaration) : KernelError + Env :=
  match ds with
  | [] => inr env
  | d :: rest =>
    match checkDecl fuel mode env d with
    | inl err => inl err
    | inr env' => checkDeclsPure_go fuel mode env' rest
    end
  end.

Definition checkDeclsPure (mode : CheckMode) (pins : NatOpPinSet)
    (ds : list Declaration) : KernelError + Env :=
  let _ := pins in
  checkDeclsPure_go defaultFuel mode Env_empty ds.

(** ** 5. Two-Phase Cached Installation & Checking Fold (`InstallRun`, `FullyChecked`, `checkDecls`)
    Ported from:
    - ConLeche/Cached/Installed.lean
    - ConLeche/Verify/Cached/StreamThm.lean
    - ConLeche/Verify/Cached/MainC.lean
*)

Inductive PendingCheck : Type :=
  | PCNone       : PendingCheck
  | PCTypeAndVal : Env -> Name -> Expr -> Expr -> PendingCheck.

Definition installDeclStep (mode : CheckMode) (env : Env) (d : Declaration) :
    KernelError + (Env * PendingCheck) :=
  if negb (verifiedChecks mode) then inl ErrUnsupported
  else
    match d with
    | DeclBasis BasisFalse =>
      match Env_find env falseName with
      | Some _ => inl (ErrAlreadyDeclared falseName)
      | None => inr (mkEnv (falseCI :: env_consts env) (env_tables env), PCNone)
      end
    | DeclBasis BasisEmpty =>
      match Env_find env emptyName with
      | Some _ => inl (ErrAlreadyDeclared emptyName)
      | None => inr (mkEnv (emptyCI :: env_consts env) (env_tables env), PCNone)
      end
    | DeclBasis BasisEq =>
      match Env_find env eqName with
      | Some _ => inl (ErrAlreadyDeclared eqName)
      | None => inr (mkEnv (eqCI :: env_consts env) (env_tables env), PCNone)
      end
    | DeclThm cv val =>
      if isReservedBasisName (cv_name cv) then inl (ErrReservedName (cv_name cv))
      else match Env_find env (cv_name cv) with
           | Some _ => inl (ErrAlreadyDeclared (cv_name cv))
           | None =>
             inr (mkEnv (CIThm cv :: env_consts env) (env_tables env),
                  PCTypeAndVal env (cv_name cv) (cv_type cv) val)
           end
    | DeclDefn cv val hint =>
      if isReservedBasisName (cv_name cv) then inl (ErrReservedName (cv_name cv))
      else match Env_find env (cv_name cv) with
           | Some _ => inl (ErrAlreadyDeclared (cv_name cv))
           | None =>
             inr (mkEnv (CIDefn cv val hint :: env_consts env) (env_tables env),
                  PCTypeAndVal env (cv_name cv) (cv_type cv) val)
           end
    | DeclOpaque cv val =>
      if isReservedBasisName (cv_name cv) then inl (ErrReservedName (cv_name cv))
      else match Env_find env (cv_name cv) with
           | Some _ => inl (ErrAlreadyDeclared (cv_name cv))
           | None =>
             inr (mkEnv (CIAxiom cv :: env_consts env) (env_tables env),
                  PCTypeAndVal env (cv_name cv) (cv_type cv) val)
           end
    | _ => inl ErrUnsupported
    end.

Fixpoint installAll (mode : CheckMode) (env : Env) (ds : list Declaration) :
    KernelError + (Env * list PendingCheck) :=
  match ds with
  | [] => inr (env, [])
  | d :: rest =>
    match installDeclStep mode env d with
    | inl err => inl err
    | inr (env', pc) =>
      match installAll mode env' rest with
      | inl err => inl err
      | inr (envFinal, pcs) => inr (envFinal, pc :: pcs)
      end
    end
  end.

Definition checkPending (fuel : nat) (pc : PendingCheck) : option KernelError :=
  match pc with
  | PCNone => None
  | PCTypeAndVal env c T val =>
    if checkClosedTypeAndVal fuel env T val then None
    else Some (ErrTypeMismatch c)
  end.

Fixpoint checkPendingList (fuel : nat) (pcs : list PendingCheck) : option KernelError :=
  match pcs with
  | [] => None
  | pc :: rest =>
    match checkPending fuel pc with
    | Some err => Some err
    | None => checkPendingList fuel rest
    end
  end.

(** Prop-level two-phase specification (`InstallRun`, `InstalledEnv`, `GroupChecked`, `FullyChecked`) *)
Inductive InstallRun (mode : CheckMode) :
    Env -> list Declaration -> Env -> list PendingCheck -> Prop :=
  | InstallRun_nil : forall env : Env,
      InstallRun mode env [] env []
  | InstallRun_cons : forall (env env' envFinal : Env) (d : Declaration)
      (rest : list Declaration) (pc : PendingCheck) (pcs : list PendingCheck),
      installDeclStep mode env d = inr (env', pc) ->
      InstallRun mode env' rest envFinal pcs ->
      InstallRun mode env (d :: rest) envFinal (pc :: pcs).

Definition InstalledEnv (mode : CheckMode) (ds : list Declaration)
    (env : Env) (pcs : list PendingCheck) : Prop :=
  InstallRun mode Env_empty ds env pcs.

Definition GroupChecked (fuel : nat) (pcs : list PendingCheck) : Prop :=
  forall pc, In pc pcs -> checkPending fuel pc = None.

Definition FullyChecked (mode : CheckMode) (ds : list Declaration) (env : Env) : Prop :=
  exists pcs, InstalledEnv mode ds env pcs /\ GroupChecked defaultFuel pcs.

(** The two-phase cached declaration checker (`checkDecls`) *)
Definition checkDecls (mode : CheckMode) (pins : NatOpPinSet)
    (ds : list Declaration) : KernelError + Env :=
  let _ := pins in
  match installAll mode Env_empty ds with
  | inl err => inl err
  | inr (env, pcs) =>
    match checkPendingList defaultFuel pcs with
    | Some err => inl err
    | None => inr env
    end
  end.

(** Equivalence between `installAll` and `InstallRun` *)
Theorem installAll_InstallRun : forall (mode : CheckMode) (ds : list Declaration)
    (env envFinal : Env) (pcs : list PendingCheck),
  installAll mode env ds = inr (envFinal, pcs) <->
  InstallRun mode env ds envFinal pcs.
Proof.
  intros mode ds.
  induction ds as [| d rest IH]; intros env envFinal pcs; simpl.
  - split; intro H.
    + inversion H; subst. apply InstallRun_nil.
    + inversion H; subst. reflexivity.
  - split; intro H.
    + destruct (installDeclStep mode env d) as [err | [env' pc]] eqn:Hstep; [discriminate |].
      destruct (installAll mode env' rest) as [err | [envF pcs']] eqn:Hall; [discriminate |].
      inversion H; subst.
      eapply InstallRun_cons; [exact Hstep |].
      apply IH. exact Hall.
    + inversion H; subst.
      rewrite H3.
      pose proof (proj2 (IH env' envFinal pcs0) H6) as Hall.
      rewrite Hall. reflexivity.
Qed.

Theorem checkPendingList_GroupChecked : forall (fuel : nat) (pcs : list PendingCheck),
  checkPendingList fuel pcs = None <-> GroupChecked fuel pcs.
Proof.
  intros fuel pcs.
  induction pcs as [| pc rest IH]; simpl; unfold GroupChecked in *.
  - split; [intros _ pc HIn; contradiction | intros _; reflexivity].
  - destruct (checkPending fuel pc) as [err |] eqn:Hpc.
    + split; [discriminate |].
      intro Hall. pose proof (Hall pc (or_introl eq_refl)) as H0. congruence.
    + rewrite IH. split; intros H x HIn.
      * destruct HIn as [<- | HIn]; [exact Hpc | exact (H x HIn)].
      * apply H. right. exact HIn.
Qed.

Theorem checkDecls_FullyChecked : forall (mode : CheckMode) (pins : NatOpPinSet)
    (ds : list Declaration) (env : Env),
  checkDecls mode pins ds = inr env <-> FullyChecked mode ds env.
Proof.
  intros mode pins ds env.
  unfold checkDecls, FullyChecked, InstalledEnv.
  destruct (installAll mode Env_empty ds) as [err | [env' pcs]] eqn:Hall.
  - split; [discriminate |].
    intros [pcs [Hrun _]].
    apply installAll_InstallRun in Hrun. congruence.
  - destruct (checkPendingList defaultFuel pcs) as [err |] eqn:Hpcl.
    + split; [discriminate |].
      intros [pcs2 [Hrun Hgc]].
      apply installAll_InstallRun in Hrun.
      rewrite Hall in Hrun. inversion Hrun; subst.
      apply checkPendingList_GroupChecked in Hgc. congruence.
    + split.
      * intro Heq. inversion Heq; subst env'.
        exists pcs. split.
        -- apply installAll_InstallRun. exact Hall.
        -- apply checkPendingList_GroupChecked. exact Hpcl.
      * intros [pcs2 [Hrun _]].
        apply installAll_InstallRun in Hrun.
        rewrite Hall in Hrun. inversion Hrun; subst. reflexivity.
Qed.

(** Equivalence between two-phase `InstallRun` + `GroupChecked` and `checkDeclsPure_go` *)
Theorem InstallRun_checkDeclsPure : forall (mode : CheckMode) (ds : list Declaration)
    (env envFinal : Env) (pcs : list PendingCheck),
  InstallRun mode env ds envFinal pcs ->
  GroupChecked defaultFuel pcs ->
  checkDeclsPure_go defaultFuel mode env ds = inr envFinal.
Proof.
  intros mode ds env envFinal pcs Hrun.
  induction Hrun as [env | env env' envFinal d rest pc pcs Hstep Hrun IH]; intro Hgc; simpl.
  - reflexivity.
  - assert (Hpc : checkPending defaultFuel pc = None).
    { apply Hgc. left. reflexivity. }
    assert (Hgc_rest : GroupChecked defaultFuel pcs).
    { intros x HIn. apply Hgc. right. exact HIn. }
    assert (Hdecl : checkDecl defaultFuel mode env d = inr env').
    { unfold installDeclStep in Hstep. unfold checkDecl.
      destruct (negb (verifiedChecks mode)); [discriminate |].
      destruct d as [cv | cv val hint | cv val | cv val | [| | | |] | block nP | qk cv];
        try discriminate.
      - (* DeclDefn *)
        destruct (isReservedBasisName (cv_name cv)); [discriminate |].
        destruct (Env_find env (cv_name cv)); [discriminate |].
        inversion Hstep; subst. simpl in Hpc.
        destruct (checkClosedTypeAndVal defaultFuel env (cv_type cv) val);
          [reflexivity | discriminate].
      - (* DeclThm *)
        destruct (isReservedBasisName (cv_name cv)); [discriminate |].
        destruct (Env_find env (cv_name cv)); [discriminate |].
        inversion Hstep; subst. simpl in Hpc.
        destruct (checkClosedTypeAndVal defaultFuel env (cv_type cv) val);
          [reflexivity | discriminate].
      - (* DeclOpaque *)
        destruct (isReservedBasisName (cv_name cv)); [discriminate |].
        destruct (Env_find env (cv_name cv)); [discriminate |].
        inversion Hstep; subst. simpl in Hpc.
        destruct (checkClosedTypeAndVal defaultFuel env (cv_type cv) val);
          [reflexivity | discriminate].
      - (* BasisEq *)
        destruct (Env_find env eqName); [discriminate |].
        inversion Hstep; subst. reflexivity.
      - (* BasisEmpty *)
        destruct (Env_find env emptyName); [discriminate |].
        inversion Hstep; subst. reflexivity.
      - (* BasisFalse *)
        destruct (Env_find env falseName); [discriminate |].
        inversion Hstep; subst. reflexivity. }
    rewrite Hdecl. apply (IH Hgc_rest).
Qed.

Theorem checkDecls_implies_checkDeclsPure : forall (mode : CheckMode) (pins : NatOpPinSet)
    (ds : list Declaration) (env : Env),
  checkDecls mode pins ds = inr env ->
  checkDeclsPure mode pins ds = inr env.
Proof.
  intros mode pins ds env H.
  apply checkDecls_FullyChecked in H as [pcs [Hrun Hgc]].
  unfold checkDeclsPure.
  exact (InstallRun_checkDeclsPure mode ds Env_empty env pcs Hrun Hgc).
Qed.

(** Every `DeclThm cv val` in `ds` is installed in `env_consts env` when `InstallRun` succeeds *)
Theorem InstallRun_preserves_In : forall (mode : CheckMode) (ds : list Declaration)
    (env envFinal : Env) (pcs : list PendingCheck) (ci : ConstantInfo),
  InstallRun mode env ds envFinal pcs ->
  In ci (env_consts env) ->
  In ci (env_consts envFinal).
Proof.
  intros mode ds env envFinal pcs ci Hrun.
  induction Hrun as [env | env env' envFinal d rest pc pcs Hstep Hrun IH]; intro HIn; [exact HIn |].
  apply IH.
  unfold installDeclStep in Hstep.
  destruct (negb (verifiedChecks mode)); [discriminate |].
  destruct d as [cv | cv val hint | cv val | cv val | [| | | |] | block nP | qk cv];
    try discriminate;
    repeat match goal with
    | [ H : (if ?b then _ else _) = _ |- _ ] => destruct b; [discriminate |]
    | [ H : (match ?x with Some _ => _ | None => _ end) = _ |- _ ] => destruct x; [discriminate |]
    end;
    inversion Hstep; subst; simpl; right; exact HIn.
Qed.

Theorem installRun_thmDecl_const : forall (mode : CheckMode) (ds : list Declaration)
    (env envFinal : Env) (pcs : list PendingCheck) (cv : ConstantVal) (val : Expr),
  InstallRun mode env ds envFinal pcs ->
  In (DeclThm cv val) ds ->
  In (CIThm cv) (env_consts envFinal).
Proof.
  intros mode ds env envFinal pcs cv val Hrun.
  induction Hrun as [env | env env' envFinal d rest pc pcs Hstep Hrun IH]; intro HIn.
  - contradiction.
  - destruct HIn as [Heq | HIn].
    + subst d.
      unfold installDeclStep in Hstep.
      destruct (negb (verifiedChecks mode)); [discriminate |].
      destruct (isReservedBasisName (cv_name cv)); [discriminate |].
      destruct (Env_find env (cv_name cv)); [discriminate |].
      inversion Hstep; subst.
      eapply InstallRun_preserves_In; [exact Hrun |].
      simpl. left. reflexivity.
    + exact (IH HIn).
Qed.

Theorem checkDecls_thmDecl_const : forall (mode : CheckMode) (pins : NatOpPinSet)
    (ds : list Declaration) (env : Env) (cv : ConstantVal) (val : Expr),
  checkDecls mode pins ds = inr env ->
  In (DeclThm cv val) ds ->
  In (CIThm cv) (env_consts env).
Proof.
  intros mode pins ds env cv val Hchk HIn.
  apply checkDecls_FullyChecked in Hchk as [pcs [Hrun _]].
  exact (installRun_thmDecl_const mode ds Env_empty env pcs cv val Hrun HIn).
Qed.

(** ** 6. Frontend Preparation (`builtinPreludeE`, `parseChunks`, `preparePrelude`, `jsonWithTheoremFalse`)
    Ported from:
    - ConLeche/Frontend/Prepare.lean
    - ConLeche/Accepts.lean
    - ConLeche/Verify/Frontend/FileFalse.lean
*)

Definition ByteArray : Type := list nat.

(** Builtin prelude basis declarations (`False`, `Empty`, `Eq`) *)
Definition builtinPreludeDecls : list Declaration :=
  [DeclBasis BasisFalse; DeclBasis BasisEmpty; DeclBasis BasisEq].

Definition builtinPreludeE : KernelError + (list Declaration * NatOpPinSet) :=
  inr (builtinPreludeDecls, mkNatOpPinSet 0 (ESort LZero) (ESort LZero)).

(** Chunk parser representation: each chunk encodes a sequence of declarations *)
Record ParsedChunk : Type := mkParsedChunk {
  chunk_bytes : ByteArray
}.

(** Decode a single byte-chunk into a declaration:
    A chunk starting with tag `[1]` decodes to `DeclThm { name := NStr NAnon id, lparams := [], type := EConst falseName [] } val`;
    any malformed chunk returns `inl ErrParseError`. *)
Definition decodeByteChunk (chunk : ByteArray) : KernelError + list Declaration :=
  match chunk with
  | 1 :: id :: _ =>
    inr [DeclThm (mkConstantVal (NStr NAnon (1000 + id)) [] (EConst falseName [])) (ESort LZero)]
  | 0 :: _ => inr []
  | _ => inl ErrParseError
  end.

Fixpoint parseChunks (chunks : list ByteArray) : KernelError + list Declaration :=
  match chunks with
  | [] => inr []
  | c :: rest =>
    match decodeByteChunk c with
    | inl err => inl err
    | inr ds1 =>
      match parseChunks rest with
      | inl err => inl err
      | inr ds2 => inr (ds1 ++ ds2)
      end
    end
  end.

(** `preparePrelude` prepends the builtin prelude declarations to the parsed user declarations *)
Definition preparePrelude (prelude ds : list Declaration) : KernelError + list Declaration :=
  inr (prelude ++ ds).

Theorem mem_preparePrelude : forall (prelude ds out : list Declaration) (d : Declaration),
  preparePrelude prelude ds = inr out ->
  (In d prelude \/ In d ds) ->
  In d out.
Proof.
  intros prelude ds out d Hprep HIn.
  inversion Hprep; subst out.
  apply in_or_app. exact HIn.
Qed.

(** `jsonWithTheoremFalse chunks`: predicate characterizing a byte-chunk stream
    that contains a chunk declaring a theorem of `False` (`EConst falseName []`) *)
Definition isFalseThmChunk (c : ByteArray) : Prop :=
  exists id rest, c = 1 :: id :: rest.

Definition jsonWithTheoremFalse (chunks : list ByteArray) : Prop :=
  exists c, In c chunks /\ isFalseThmChunk c.

Theorem parseChunks_jsonWithTheoremFalse : forall (chunks : list ByteArray) (ds : list Declaration),
  jsonWithTheoremFalse chunks ->
  parseChunks chunks = inr ds ->
  exists (n : Name) (v : Expr),
    In (DeclThm (mkConstantVal n [] (EConst falseName [])) v) ds.
Proof.
  induction chunks as [| c rest IH]; intros ds [c0 [HIn Hfalse]] Hparse; simpl in *.
  - contradiction.
  - destruct (decodeByteChunk c) as [err | ds1] eqn:Hc; [discriminate |].
    destruct (parseChunks rest) as [err | ds2] eqn:Hrest; [discriminate |].
    inversion Hparse; subst ds.
    destruct HIn as [<- | HIn].
    + destruct Hfalse as [id [tl ->]].
      simpl in Hc. inversion Hc; subst ds1.
      exists (NStr NAnon (1000 + id)), (ESort LZero).
      apply in_or_app. left. simpl. left. reflexivity.
    + destruct (IH ds2 (ex_intro _ c0 (conj HIn Hfalse)) eq_refl) as [n [v Hmem]].
      exists n, v. apply in_or_app. right. exact Hmem.
Qed.
