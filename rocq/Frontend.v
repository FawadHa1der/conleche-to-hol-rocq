(** * Frontend.v: Executable Checker, Two-Phase Declaration Fold, and Frontend Pipeline
    Ported from:
    - ConLeche/Kernel/Checker.lean
    - ConLeche/Kernel/CheckDecl.lean
    - ConLeche/Cached/Installed.lean
    - ConLeche/Frontend/ExportC.lean
    - ConLeche/Frontend/Prepare.lean
    - ConLeche/Accepts.lean
    - ConLeche/Verify/Frontend/FalseLines.lean
    - ConLeche/Verify/Frontend/ApplyLine.lean
    - ConLeche/Verify/Frontend/FileFalse.lean
*)

From Stdlib Require Import Arith.PeanoNat.
From Stdlib Require Import Bool.Bool.
From Stdlib Require Import Lists.List.
From Stdlib Require Import micromega.Lia.
From ConLeche Require Import SetTheory.
From ConLeche Require Import Syntax.
From ConLeche Require Import Denotes.
From ConLeche Require Import Semantics.
From ConLeche Require Import Kernel BasisSyntax SyntaxEquality LevelCompare.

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

Definition checkNatLitWf (env : Env) : bool :=
  match Env_find env natZeroName, Env_find env natSuccName with
  | Some ci0, Some ci1 =>
    match cv_lparams (toConstantVal ci0), cv_lparams (toConstantVal ci1) with
    | [], [] => true
    | _, _ => false
    end
  | _, _ => false
  end.

Theorem checkNatLitWf_sound : forall env : Env,
  checkNatLitWf env = true -> natLit_wf env.
Proof.
  intros env H. unfold checkNatLitWf in H.
  destruct (Env_find env natZeroName) as [ci0 |] eqn:H0; [| discriminate].
  destruct (Env_find env natSuccName) as [ci1 |] eqn:H1; [| discriminate].
  destruct (cv_lparams (toConstantVal ci0)) eqn:Hl0; [| discriminate].
  destruct (cv_lparams (toConstantVal ci1)) eqn:Hl1; [| discriminate].
  exists ci0, ci1. repeat split; assumption.
Qed.

Definition checkStrLitWf (env : Env) : bool :=
  checkNatLitWf env &&
  match Env_find env listNilName, Env_find env listConsName,
        Env_find env charName, Env_find env charOfNatName,
        Env_find env stringOfListName with
  | Some ciNil, Some ciCons, Some ciChar, Some ciOfNat, Some ciStr =>
    list_Name_eqb (cv_lparams (toConstantVal ciNil)) [uParamName] &&
    list_Name_eqb (cv_lparams (toConstantVal ciCons)) [uParamName] &&
    list_Name_eqb (cv_lparams (toConstantVal ciChar)) [] &&
    list_Name_eqb (cv_lparams (toConstantVal ciOfNat)) [] &&
    list_Name_eqb (cv_lparams (toConstantVal ciStr)) []
  | _, _, _, _, _ => false
  end.

Theorem checkStrLitWf_sound : forall env : Env,
  checkStrLitWf env = true -> strLit_wf env.
Proof.
  intros env H. unfold checkStrLitWf in H.
  apply andb_true_iff in H as [Hnat Hrest].
  destruct (Env_find env listNilName) as [ciNil |] eqn:HNil; [| discriminate].
  destruct (Env_find env listConsName) as [ciCons |] eqn:HCons; [| discriminate].
  destruct (Env_find env charName) as [ciChar |] eqn:HChar; [| discriminate].
  destruct (Env_find env charOfNatName) as [ciOfNat |] eqn:HOfNat; [| discriminate].
  destruct (Env_find env stringOfListName) as [ciStr |] eqn:HStr; [| discriminate].
  apply andb_true_iff in Hrest as [H1234 H5].
  apply andb_true_iff in H1234 as [H123 H4].
  apply andb_true_iff in H123 as [H12 H3].
  apply andb_true_iff in H12 as [H1 H2].
  apply list_Name_eqb_eq in H1.
  apply list_Name_eqb_eq in H2.
  apply list_Name_eqb_eq in H3.
  apply list_Name_eqb_eq in H4.
  apply list_Name_eqb_eq in H5.
  split; [exact (checkNatLitWf_sound env Hnat) |].
  exists ciNil, ciCons, ciChar, ciOfNat, ciStr.
  repeat split; assumption.
Qed.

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
    | ELit (LitNat n) =>
      if checkNatLitWf env
      then inferType fuel' env Gamma (natLitToConstructor n)
      else None
    | ELit (LitStr s) =>
      if checkStrLitWf env
      then inferType fuel' env Gamma (strLitToConstructor s)
      else None
    | _ => None
    end
  end

with isDefEq (fuel : nat) (env : Env) (Gamma : list Expr) (a b : Expr) : bool :=
  match fuel with
  | 0 => false
  | S fuel' =>
    let isProofIrrel :=
      match inferType fuel' env Gamma a with
      | Some ta =>
        match inferType fuel' env Gamma ta with
        | Some tta =>
          match whnf fuel' env tta with
          | ESort u => UniverseCompare.acceptEquiv u LZero
          | _ => false
          end
        | None => false
        end
      | None => false
      end in
    if isProofIrrel then true
    else
      let wa := whnf fuel' env a in
      let wb := whnf fuel' env b in
      let isEtaL :=
        match wa with
        | ELam A1 b1 =>
          match inferType fuel' env Gamma wb with
          | Some tb =>
            match whnf fuel' env tb with
            | EForall A2 B =>
              if isDefEq fuel' env Gamma A2 A1 &&
                 isDefEq fuel' env (A1 :: Gamma) b1 (EApp (liftN 1 0 wb) (EBVar 0)) then
                let isPropDom :=
                  match inferType fuel' env Gamma A1 with
                  | Some s =>
                    match whnf fuel' env s with
                    | ESort u => UniverseCompare.acceptEquiv u LZero
                    | _ => false
                    end
                  | None => false
                  end in
                if isPropDom then true
                else
                  match inferType fuel' env (A1 :: Gamma) b1 with
                  | Some t1 => isDefEq fuel' env (A1 :: Gamma) t1 B
                  | None => false
                  end
              else false
            | _ => false
            end
          | None => false
          end
        | _ => false
        end in
      if isEtaL then true
      else
        match wa, wb with
        | EBVar i, EBVar j => Nat.eqb i j
        | ESort u, ESort v => UniverseCompare.acceptEquiv u v
        | EConst c1 ls1, EConst c2 ls2 => Name_eqb c1 c2 && UniverseCompare.acceptEquivList ls1 ls2
        | EApp f1 a1, EApp f2 a2 =>
          isDefEq fuel' env Gamma f1 f2 && isDefEq fuel' env Gamma a1 a2
        | EForall A1 B1, EForall A2 B2 =>
          isDefEq fuel' env Gamma A1 A2 && isDefEq fuel' env (A2 :: Gamma) B1 B2
        | ELam A1 b1, ELam A2 b2 =>
          if isDefEq fuel' env Gamma A1 A2 && isDefEq fuel' env (A2 :: Gamma) b1 b2 then
            if negb (usesVar 0 b1) && negb (usesVar 0 b2) then true
            else
              let isPropDom :=
                match inferType fuel' env Gamma A2 with
                | Some s =>
                  match whnf fuel' env s with
                  | ESort u => UniverseCompare.acceptEquiv u LZero
                  | _ => false
                  end
                | None => false
                end in
              if isPropDom then true
              else
                match inferType fuel' env (A2 :: Gamma) b1, inferType fuel' env (A2 :: Gamma) b2 with
                | Some t1, Some t2 => isDefEq fuel' env (A2 :: Gamma) t1 t2
                | _, _ => false
                end
          else false
        | ELit (LitNat n1), ELit (LitNat n2) => Nat.eqb n1 n2
        | ELit (LitStr s1), ELit (LitStr s2) => list_nat_eqb s1 s2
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
      destruct e as [i | idx ty | u | c ls | f a | A b | A B | T0 v b | [n | s] | s i sub];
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
      * (* ELit LitNat *)
        destruct (checkNatLitWf env) eqn:Hwf; [| discriminate].
        apply Infer_litNat.
        -- exact (checkNatLitWf_sound env Hwf).
        -- apply IHinf. exact H.
      * (* ELit LitStr *)
        destruct (checkStrLitWf env) eqn:Hwf; [| discriminate].
        apply Infer_litStr.
        -- exact (checkStrLitWf_sound env Hwf).
        -- apply IHinf. exact H.
    + intros Gamma a b H. simpl in H.
      destruct (match inferType fuel' env Gamma a with
                | Some ta =>
                  match inferType fuel' env Gamma ta with
                  | Some tta =>
                    match whnf fuel' env tta with
                    | ESort u => UniverseCompare.acceptEquiv u LZero
                    | _ => false
                    end
                  | None => false
                  end
                | None => false
                end) eqn:Hpi.
      * (* Proof irrelevance (DefEq_proofIrrel) *)
        destruct (inferType fuel' env Gamma a) as [ta |] eqn:Hta; [| discriminate].
        destruct (inferType fuel' env Gamma ta) as [tta |] eqn:Htta; [| discriminate].
        destruct (whnf fuel' env tta) eqn:Hwtta; try discriminate.
        pose proof (whnf_sound fuel' env Gamma tta) as Hredtta.
        rewrite Hwtta in Hredtta.
        eapply DefEq_proofIrrel.
        -- apply IHinf. exact Hta.
        -- apply IHinf. exact Htta.
        -- exact Hredtta.
        -- exact Hpi.
      * eapply DefEq_redLR; [apply (whnf_sound fuel' env Gamma a) | apply (whnf_sound fuel' env Gamma b) |].
        set (wa := whnf fuel' env a) in *.
        set (wb := whnf fuel' env b) in *.
        destruct (match wa with
                  | ELam A1 b1 =>
                    match inferType fuel' env Gamma wb with
                    | Some tb =>
                      match whnf fuel' env tb with
                      | EForall A2 B =>
                        if isDefEq fuel' env Gamma A2 A1 &&
                           isDefEq fuel' env (A1 :: Gamma) b1 (EApp (liftN 1 0 wb) (EBVar 0)) then
                          if match inferType fuel' env Gamma A1 with
                             | Some s =>
                               match whnf fuel' env s with
                               | ESort u => UniverseCompare.acceptEquiv u LZero
                               | _ => false
                               end
                             | None => false
                             end then true
                          else
                            match inferType fuel' env (A1 :: Gamma) b1 with
                            | Some t1 => isDefEq fuel' env (A1 :: Gamma) t1 B
                            | None => false
                            end
                        else false
                      | _ => false
                      end
                    | None => false
                    end
                  | _ => false
                  end) eqn:Heta.
        -- (* Eta-expansion (DefEq_etaProp / DefEq_eta) *)
           destruct wa as [| | | | | A1 b1 | | | |]; try discriminate.
           destruct (inferType fuel' env Gamma wb) as [tb |] eqn:Htb; [| discriminate].
           destruct (whnf fuel' env tb) as [| | | | | | A2 B | | |] eqn:Hwtb; try discriminate.
           destruct (isDefEq fuel' env Gamma A2 A1 &&
                     isDefEq fuel' env (A1 :: Gamma) b1 (EApp (liftN 1 0 wb) (EBVar 0))) eqn:HetaAB;
             [| discriminate].
           apply andb_true_iff in HetaAB as [HA21 Hb1].
           pose proof (whnf_sound fuel' env Gamma tb) as Hredtb.
           rewrite Hwtb in Hredtb.
           destruct (match inferType fuel' env Gamma A1 with
                     | Some s =>
                       match whnf fuel' env s with
                       | ESort u => UniverseCompare.acceptEquiv u LZero
                       | _ => false
                       end
                     | None => false
                     end) eqn:HpropA1.
           ++ destruct (inferType fuel' env Gamma A1) as [s |] eqn:Hs; [| discriminate].
              destruct (whnf fuel' env s) eqn:Hws; try discriminate.
              pose proof (whnf_sound fuel' env Gamma s) as Hreds.
              rewrite Hws in Hreds.
              eapply DefEq_etaProp.
              ** apply IHinf. exact Htb.
              ** exact Hredtb.
              ** apply IHdef. exact HA21.
              ** apply IHdef. exact Hb1.
              ** apply IHinf. exact Hs.
              ** exact Hreds.
              ** exact HpropA1.
           ++ destruct (inferType fuel' env (A1 :: Gamma) b1) as [t1 |] eqn:Ht1; [| discriminate].
              eapply DefEq_eta.
              ** apply IHinf. exact Htb.
              ** exact Hredtb.
              ** apply IHdef. exact HA21.
              ** apply IHdef. exact Hb1.
              ** apply IHinf. exact Ht1.
              ** apply IHdef. exact Heta.
        -- (* Structural comparison on whnf *)
           destruct wa as [i1 | idx1 ty1 | u1 | c1 ls1 | f1 a1 | e1 e2 | A1 B1 | T1 v1 b1 | [n1 | s1] | sn1 idx1 sub1],
                    wb as [i2 | idx2 ty2 | u2 | c2 ls2 | f2 a2 | e3 e4 | A2 B2 | T2 v2 b2 | [n2 | s2] | sn2 idx2 sub2];
             try discriminate.
           ++ (* EBVar *)
              apply Nat.eqb_eq in H. subst. apply DefEq_refl.
           ++ (* ESort *)
              apply DefEq_sort. exact H.
           ++ (* EConst *)
              apply andb_true_iff in H as [Hc Hls].
              apply Name_eqb_eq in Hc. subst.
              apply DefEq_const. exact Hls.
           ++ (* EApp *)
              apply andb_true_iff in H as [Hf Ha].
              apply DefEq_app; [apply IHdef; exact Hf | apply IHdef; exact Ha].
           ++ (* ELam *)
              destruct (isDefEq fuel' env Gamma e1 e3 && isDefEq fuel' env (e3 :: Gamma) e2 e4) eqn:HAB;
                [| discriminate].
              apply andb_true_iff in HAB as [HA Hb].
              destruct (negb (usesVar 0 e2) && negb (usesVar 0 e4)) eqn:Hconst.
              ** apply andb_true_iff in Hconst as [Hc1 Hc2].
                 apply negb_true_iff in Hc1. apply negb_true_iff in Hc2.
                 apply DefEq_lamConst; [apply IHdef; exact HA | apply IHdef; exact Hb | exact Hc1 | exact Hc2].
              ** destruct (match inferType fuel' env Gamma e3 with
                           | Some s =>
                             match whnf fuel' env s with
                             | ESort u => UniverseCompare.acceptEquiv u LZero
                             | _ => false
                             end
                           | None => false
                           end) eqn:Hprop.
                 --- destruct (inferType fuel' env Gamma e3) as [s |] eqn:Hs; [| discriminate].
                     destruct (whnf fuel' env s) eqn:Hws; try discriminate.
                     pose proof (whnf_sound fuel' env Gamma s) as Hreds.
                     rewrite Hws in Hreds.
                     eapply DefEq_lamProp.
                     +++ apply IHdef. exact HA.
                     +++ apply IHdef. exact Hb.
                     +++ apply IHinf. exact Hs.
                     +++ exact Hreds.
                     +++ exact Hprop.
                 --- destruct (inferType fuel' env (e3 :: Gamma) e2) as [t1 |] eqn:Ht1; [| discriminate].
                     destruct (inferType fuel' env (e3 :: Gamma) e4) as [t2 |] eqn:Ht2; [| discriminate].
                     eapply DefEq_lam.
                     +++ apply IHdef. exact HA.
                     +++ apply IHdef. exact Hb.
                     +++ apply IHinf. exact Ht1.
                     +++ apply IHinf. exact Ht2.
                     +++ apply IHdef. exact H.
           ++ (* EForall *)
              apply andb_true_iff in H as [HA HB].
              apply DefEq_pi; [apply IHdef; exact HA | apply IHdef; exact HB].
           ++ (* ELit LitNat *)
              apply Nat.eqb_eq in H. subst. apply DefEq_refl.
           ++ (* ELit LitStr *)
              apply list_nat_eqb_eq in H. subst. apply DefEq_refl.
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

(** ** 3. Pinned Basis Constants (`False`, `Empty`, `Eq`, `Nat`, `Quot`) and Kernel Errors *)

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

Definition falseCI : ConstantInfo := BasisSyntax.falseRaw.

Definition emptyCI : ConstantInfo := BasisSyntax.emptyRaw.

Definition eqType : Expr :=
  EForall (ESort (LParam uParamName))
    (EForall (EBVar 0)
      (EForall (EBVar 1) (ESort LZero))).

Definition eqCI : ConstantInfo := BasisSyntax.eqRaw.

Definition natCI : ConstantInfo := BasisSyntax.natRaw.

Definition quotCI : ConstantInfo :=
  CIInd (mkConstantVal quotName [uParamName] (ESort (LParam uParamName))) defaultCaps.

Definition isReservedBasisName (n : Name) : bool :=
  Name_eqb n falseName || Name_eqb n emptyName || Name_eqb n eqName.

Theorem isReservedBasisName_false_iff : forall n : Name,
  isReservedBasisName n = false <->
  (n <> falseName /\ n <> emptyName /\ n <> eqName).
Proof.
  intro n. unfold isReservedBasisName.
  rewrite !orb_false_iff, !Name_eqb_neq. tauto.
Qed.

Definition isSortExpr (e : Expr) : bool :=
  match e with
  | ESort _ => true
  | _ => false
  end.

Theorem isSortExpr_sound : forall e : Expr,
  isSortExpr e = true -> exists u : Level, e = ESort u.
Proof.
  intros [i | idx ty | u | c ls | f a | A b | A B | T v b | l | s i sub] H;
    simpl in H; try discriminate.
  exists u. reflexivity.
Qed.

(** Default fuel for kernel typechecking *)
Definition defaultFuel : nat := 1000.

(** Check that `T` is a closed type (infers a sort) *)
Definition checkClosedType (fuel : nat) (env : Env) (T : Expr) : bool :=
  looseBVarsBounded 0 T &&
  match inferType fuel env [] T with
  | Some s =>
    match whnf fuel env s with
    | ESort _ => true
    | _ => false
    end
  | None => false
  end.

Theorem checkClosedType_sound : forall (fuel : nat) (env : Env) (T : Expr),
  checkClosedType fuel env T = true ->
  looseBVarsBounded 0 T = true /\
  exists (s : Expr) (u : Level),
    Infer env [] T s /\
    Red env [] s (ESort u).
Proof.
  intros fuel env T H.
  unfold checkClosedType in H.
  apply andb_true_iff in H as [HT0 Hs0].
  destruct (inferType fuel env [] T) as [s |] eqn:Hs; [| discriminate].
  destruct (whnf fuel env s) eqn:Hws; try discriminate.
  split; [exact HT0 |].
  exists s, l.
  pose proof (whnf_sound fuel env [] s) as Hreds.
  rewrite Hws in Hreds.
  exact (conj (inferType_sound fuel env [] T s Hs) Hreds).
Qed.

(** Check that `T` is a sort expression or a well-typed closed sort-ending Π-telescope *)
Definition checkSortTele (fuel : nat) (env : Env) (T : Expr) : bool :=
  isSortExpr T || (isSortTele T && checkClosedType fuel env T).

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

(** ** 4. Pure Single-Pass Declaration Checker (`checkDecl`, `checkDeclsPure`)
    Supports:
    - `DeclBasis` (`BasisFalse`, `BasisEmpty`, `BasisEq`, `BasisNat`, `BasisQuot`)
    - `DeclDefn`, `DeclThm`, `DeclOpaque`
    - `DeclQuot` (`QType`, `QCtor`, `QLift`, `QInd`) with sort-telescope checking
    - `DeclInd` (inductive type formers `CIInd`, constructors `CICtor`, and recursors `CIRec`)
*)

Definition checkDecl (fuel : nat) (mode : CheckMode) (env : Env) (d : Declaration) :
    KernelError + Env :=
  if negb (verifiedChecks mode) then inl ErrUnsupported
  else
    match d with
    | DeclBasis BasisFalse =>
      match Env_find env falseName with
      | Some _ => inl (ErrAlreadyDeclared falseName)
      | None =>
        match Env_find env falseRecName with
        | Some _ => inl (ErrAlreadyDeclared falseRecName)
        | None => inr (BasisSyntax.falseInstalledEnv env)
        end
      end
    | DeclBasis BasisEmpty =>
      match Env_find env emptyName with
      | Some _ => inl (ErrAlreadyDeclared emptyName)
      | None =>
        match Env_find env emptyRecName with
        | Some _ => inl (ErrAlreadyDeclared emptyRecName)
        | None => inr (BasisSyntax.emptyInstalledEnv env)
        end
      end
    | DeclBasis BasisEq =>
      match Env_find env eqName with
      | Some _ => inl (ErrAlreadyDeclared eqName)
      | None =>
        match Env_find env eqReflName with
        | Some _ => inl (ErrAlreadyDeclared eqReflName)
        | None =>
          match Env_find env eqRecName with
          | Some _ => inl (ErrAlreadyDeclared eqRecName)
          | None => inr (BasisSyntax.eqInstalledEnv env)
          end
        end
      end
    | DeclBasis BasisNat =>
      match Env_find env natName with
      | Some _ => inl (ErrAlreadyDeclared natName)
      | None =>
        match Env_find env natZeroName with
        | Some _ => inl (ErrAlreadyDeclared natZeroName)
        | None =>
          match Env_find env natSuccName with
          | Some _ => inl (ErrAlreadyDeclared natSuccName)
          | None =>
            match Env_find env natRecName with
            | Some _ => inl (ErrAlreadyDeclared natRecName)
            | None => inr (BasisSyntax.natInstalledEnv env)
            end
          end
        end
      end
    | DeclBasis BasisQuot =>
      match Env_find env eqName with
      | None => inl ErrUnsupported
      | Some eqPin => if ci_eq_dec eqPin eqCI then
        match Env_find env quotName with
        | Some _ => inl (ErrAlreadyDeclared quotName)
        | None =>
          match Env_find env quotMkName with
          | Some _ => inl (ErrAlreadyDeclared quotMkName)
          | None =>
            match Env_find env quotLiftName with
            | Some _ => inl (ErrAlreadyDeclared quotLiftName)
            | None =>
              match Env_find env quotIndName with
              | Some _ => inl (ErrAlreadyDeclared quotIndName)
              | None =>
                match Env_find env quotSoundName with
                | Some _ => inl (ErrAlreadyDeclared quotSoundName)
                | None => inr (BasisSyntax.quotInstalledEnv env)
                end
              end
            end
          end
        end
        else inl ErrUnsupported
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
    | DeclQuot qk cv =>
      match qk with
      | QSound => inl ErrUnsupported
      | _ =>
        if isReservedBasisName (cv_name cv) then inl (ErrReservedName (cv_name cv))
        else match Env_find env (cv_name cv) with
             | Some _ => inl (ErrAlreadyDeclared (cv_name cv))
             | None =>
               if checkSortTele defaultFuel env (cv_type cv)
               then inr (mkEnv (CIAxiom cv :: env_consts env) (env_tables env))
               else inl (ErrIllFormedDecl (cv_name cv))
             end
      end
    | DeclInd [CIInd cv caps] _ =>
      if isReservedBasisName (cv_name cv) then inl (ErrReservedName (cv_name cv))
      else match Env_find env (cv_name cv) with
           | Some _ => inl (ErrAlreadyDeclared (cv_name cv))
           | None =>
             if checkSortTele defaultFuel env (cv_type cv)
             then inr (mkEnv (CIInd cv caps :: env_consts env) (env_tables env))
             else inl (ErrIllFormedDecl (cv_name cv))
           end
    | DeclInd [CIInd cv caps; CIRec rcv majorIdx rulePrefix (rl :: rules)] _ =>
      if isReservedBasisName (cv_name cv) then inl (ErrReservedName (cv_name cv))
      else match Env_find env (cv_name cv) with
           | Some _ => inl (ErrAlreadyDeclared (cv_name cv))
           | None =>
             if checkSortTele defaultFuel env (cv_type cv) then
               let env1 := mkEnv (CIInd cv caps :: env_consts env) (env_tables env) in
               if isReservedBasisName (cv_name rcv) then inl (ErrReservedName (cv_name rcv))
               else match Env_find env1 (cv_name rcv) with
                    | Some _ => inl (ErrAlreadyDeclared (cv_name rcv))
                    | None =>
                      if checkClosedTypeAndVal fuel env1 (cv_type rcv) (rr_rhs rl)
                      then inr (mkEnv (CIRec rcv majorIdx rulePrefix (rl :: rules) :: env_consts env1)
                                      (env_tables env1))
                      else inl (ErrTypeMismatch (cv_name rcv))
                    end
             else inl (ErrIllFormedDecl (cv_name cv))
           end
    | DeclInd [CIInd cv caps; CICtor ccv numParams numFields; CIRec rcv majorIdx rulePrefix (rl :: rules)] _ =>
      if isReservedBasisName (cv_name cv) then inl (ErrReservedName (cv_name cv))
      else match Env_find env (cv_name cv) with
           | Some _ => inl (ErrAlreadyDeclared (cv_name cv))
           | None =>
             if checkSortTele defaultFuel env (cv_type cv) then
               let env1 := mkEnv (CIInd cv caps :: env_consts env) (env_tables env) in
               if isReservedBasisName (cv_name ccv) then inl (ErrReservedName (cv_name ccv))
               else match Env_find env1 (cv_name ccv) with
                    | Some _ => inl (ErrAlreadyDeclared (cv_name ccv))
                    | None =>
                      if checkSortTele defaultFuel env1 (cv_type ccv) then
                        let env2 := mkEnv (CICtor ccv numParams numFields :: env_consts env1) (env_tables env1) in
                        if isReservedBasisName (cv_name rcv) then inl (ErrReservedName (cv_name rcv))
                        else match Env_find env2 (cv_name rcv) with
                             | Some _ => inl (ErrAlreadyDeclared (cv_name rcv))
                             | None =>
                               if checkClosedTypeAndVal fuel env2 (cv_type rcv) (rr_rhs rl)
                               then inr (mkEnv (CIRec rcv majorIdx rulePrefix (rl :: rules) :: env_consts env2)
                                               (env_tables env2))
                               else inl (ErrTypeMismatch (cv_name rcv))
                             end
                      else inl (ErrIllFormedDecl (cv_name ccv))
                    end
             else inl (ErrIllFormedDecl (cv_name cv))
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
  if isSortExpr (pin_div pins) && isSortExpr (pin_mod pins)
  then checkDeclsPure_go defaultFuel mode Env_empty ds
  else inl ErrUnsupported.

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
      | None =>
        match Env_find env falseRecName with
        | Some _ => inl (ErrAlreadyDeclared falseRecName)
        | None => inr (BasisSyntax.falseInstalledEnv env, PCNone)
        end
      end
    | DeclBasis BasisEmpty =>
      match Env_find env emptyName with
      | Some _ => inl (ErrAlreadyDeclared emptyName)
      | None =>
        match Env_find env emptyRecName with
        | Some _ => inl (ErrAlreadyDeclared emptyRecName)
        | None => inr (BasisSyntax.emptyInstalledEnv env, PCNone)
        end
      end
    | DeclBasis BasisEq =>
      match Env_find env eqName with
      | Some _ => inl (ErrAlreadyDeclared eqName)
      | None =>
        match Env_find env eqReflName with
        | Some _ => inl (ErrAlreadyDeclared eqReflName)
        | None =>
          match Env_find env eqRecName with
          | Some _ => inl (ErrAlreadyDeclared eqRecName)
          | None => inr (BasisSyntax.eqInstalledEnv env, PCNone)
          end
        end
      end
    | DeclBasis BasisNat =>
      match Env_find env natName with
      | Some _ => inl (ErrAlreadyDeclared natName)
      | None =>
        match Env_find env natZeroName with
        | Some _ => inl (ErrAlreadyDeclared natZeroName)
        | None =>
          match Env_find env natSuccName with
          | Some _ => inl (ErrAlreadyDeclared natSuccName)
          | None =>
            match Env_find env natRecName with
            | Some _ => inl (ErrAlreadyDeclared natRecName)
            | None => inr (BasisSyntax.natInstalledEnv env, PCNone)
            end
          end
        end
      end
    | DeclBasis BasisQuot =>
      match Env_find env eqName with
      | None => inl ErrUnsupported
      | Some eqPin => if ci_eq_dec eqPin eqCI then
        match Env_find env quotName with
        | Some _ => inl (ErrAlreadyDeclared quotName)
        | None =>
          match Env_find env quotMkName with
          | Some _ => inl (ErrAlreadyDeclared quotMkName)
          | None =>
            match Env_find env quotLiftName with
            | Some _ => inl (ErrAlreadyDeclared quotLiftName)
            | None =>
              match Env_find env quotIndName with
              | Some _ => inl (ErrAlreadyDeclared quotIndName)
              | None =>
                match Env_find env quotSoundName with
                | Some _ => inl (ErrAlreadyDeclared quotSoundName)
                | None => inr (BasisSyntax.quotInstalledEnv env, PCNone)
                end
              end
            end
          end
        end
        else inl ErrUnsupported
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
    | DeclQuot qk cv =>
      match qk with
      | QSound => inl ErrUnsupported
      | _ =>
        if isReservedBasisName (cv_name cv) then inl (ErrReservedName (cv_name cv))
        else match Env_find env (cv_name cv) with
             | Some _ => inl (ErrAlreadyDeclared (cv_name cv))
             | None =>
               if checkSortTele defaultFuel env (cv_type cv)
               then inr (mkEnv (CIAxiom cv :: env_consts env) (env_tables env), PCNone)
               else inl (ErrIllFormedDecl (cv_name cv))
             end
      end
    | DeclInd [CIInd cv caps] _ =>
      if isReservedBasisName (cv_name cv) then inl (ErrReservedName (cv_name cv))
      else match Env_find env (cv_name cv) with
           | Some _ => inl (ErrAlreadyDeclared (cv_name cv))
           | None =>
             if checkSortTele defaultFuel env (cv_type cv)
             then inr (mkEnv (CIInd cv caps :: env_consts env) (env_tables env), PCNone)
             else inl (ErrIllFormedDecl (cv_name cv))
           end
    | DeclInd [CIInd cv caps; CIRec rcv majorIdx rulePrefix (rl :: rules)] _ =>
      if isReservedBasisName (cv_name cv) then inl (ErrReservedName (cv_name cv))
      else match Env_find env (cv_name cv) with
           | Some _ => inl (ErrAlreadyDeclared (cv_name cv))
           | None =>
             if checkSortTele defaultFuel env (cv_type cv) then
               let env1 := mkEnv (CIInd cv caps :: env_consts env) (env_tables env) in
               if isReservedBasisName (cv_name rcv) then inl (ErrReservedName (cv_name rcv))
               else match Env_find env1 (cv_name rcv) with
                    | Some _ => inl (ErrAlreadyDeclared (cv_name rcv))
                    | None =>
                      inr (mkEnv (CIRec rcv majorIdx rulePrefix (rl :: rules) :: env_consts env1)
                                 (env_tables env1),
                           PCTypeAndVal env1 (cv_name rcv) (cv_type rcv) (rr_rhs rl))
                    end
             else inl (ErrIllFormedDecl (cv_name cv))
           end
    | DeclInd [CIInd cv caps; CICtor ccv numParams numFields; CIRec rcv majorIdx rulePrefix (rl :: rules)] _ =>
      if isReservedBasisName (cv_name cv) then inl (ErrReservedName (cv_name cv))
      else match Env_find env (cv_name cv) with
           | Some _ => inl (ErrAlreadyDeclared (cv_name cv))
           | None =>
             if checkSortTele defaultFuel env (cv_type cv) then
               let env1 := mkEnv (CIInd cv caps :: env_consts env) (env_tables env) in
               if isReservedBasisName (cv_name ccv) then inl (ErrReservedName (cv_name ccv))
               else match Env_find env1 (cv_name ccv) with
                    | Some _ => inl (ErrAlreadyDeclared (cv_name ccv))
                    | None =>
                      if checkSortTele defaultFuel env1 (cv_type ccv) then
                        let env2 := mkEnv (CICtor ccv numParams numFields :: env_consts env1) (env_tables env1) in
                        if isReservedBasisName (cv_name rcv) then inl (ErrReservedName (cv_name rcv))
                        else match Env_find env2 (cv_name rcv) with
                             | Some _ => inl (ErrAlreadyDeclared (cv_name rcv))
                             | None =>
                               inr (mkEnv (CIRec rcv majorIdx rulePrefix (rl :: rules) :: env_consts env2)
                                          (env_tables env2),
                                    PCTypeAndVal env2 (cv_name rcv) (cv_type rcv) (rr_rhs rl))
                             end
                      else inl (ErrIllFormedDecl (cv_name ccv))
                    end
             else inl (ErrIllFormedDecl (cv_name cv))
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

Definition FullyChecked (mode : CheckMode) (pins : NatOpPinSet)
    (ds : list Declaration) (env : Env) : Prop :=
  isSortExpr (pin_div pins) && isSortExpr (pin_mod pins) = true /\
  exists pcs, InstalledEnv mode ds env pcs /\ GroupChecked defaultFuel pcs.

(** The two-phase cached declaration checker (`checkDecls`) *)
Definition checkDecls (mode : CheckMode) (pins : NatOpPinSet)
    (ds : list Declaration) : KernelError + Env :=
  if isSortExpr (pin_div pins) && isSortExpr (pin_mod pins) then
    match installAll mode Env_empty ds with
    | inl err => inl err
    | inr (env, pcs) =>
      match checkPendingList defaultFuel pcs with
      | Some err => inl err
      | None => inr env
      end
    end
  else inl ErrUnsupported.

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
  checkDecls mode pins ds = inr env <-> FullyChecked mode pins ds env.
Proof.
  intros mode pins ds env.
  unfold checkDecls, FullyChecked, InstalledEnv.
  destruct (isSortExpr (pin_div pins) && isSortExpr (pin_mod pins)) eqn:Hpins.
  - destruct (installAll mode Env_empty ds) as [err | [env' pcs]] eqn:Hall.
    + split; [discriminate |].
      intros [_ [pcs [Hrun _]]].
      apply installAll_InstallRun in Hrun. congruence.
    + destruct (checkPendingList defaultFuel pcs) as [err |] eqn:Hpcl.
      * split; [discriminate |].
        intros [_ [pcs2 [Hrun Hgc]]].
        apply installAll_InstallRun in Hrun.
        rewrite Hall in Hrun. inversion Hrun; subst.
        apply checkPendingList_GroupChecked in Hgc. congruence.
      * split.
        -- intro Heq. inversion Heq; subst env'.
           split; [reflexivity |].
           exists pcs. split.
           ++ apply installAll_InstallRun. exact Hall.
           ++ apply checkPendingList_GroupChecked. exact Hpcl.
        -- intros [_ [pcs2 [Hrun _]]].
           apply installAll_InstallRun in Hrun.
           rewrite Hall in Hrun. inversion Hrun; subst. reflexivity.
  - split; [discriminate | intros [H0 _]; discriminate].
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
        destruct (Env_find env eqReflName); [discriminate |].
        destruct (Env_find env eqRecName); [discriminate |].
        inversion Hstep; subst. reflexivity.
      - (* BasisNat *)
        destruct (Env_find env natName); [discriminate |].
        destruct (Env_find env natZeroName); [discriminate |].
        destruct (Env_find env natSuccName); [discriminate |].
        destruct (Env_find env natRecName); [discriminate |].
        inversion Hstep; subst. reflexivity.
      - (* BasisEmpty *)
        destruct (Env_find env emptyName); [discriminate |].
        destruct (Env_find env emptyRecName); [discriminate |].
        inversion Hstep; subst. reflexivity.
      - (* BasisFalse *)
        destruct (Env_find env falseName); [discriminate |].
        destruct (Env_find env falseRecName); [discriminate |].
        inversion Hstep; subst. reflexivity.
      - (* BasisQuot *)
        destruct (Env_find env eqName) as [eqPin|]; [|discriminate].
        destruct (ci_eq_dec eqPin eqCI); [|discriminate].
        destruct (Env_find env quotName); [discriminate |].
        destruct (Env_find env quotMkName); [discriminate |].
        destruct (Env_find env quotLiftName); [discriminate |].
        destruct (Env_find env quotIndName); [discriminate |].
        destruct (Env_find env quotSoundName); [discriminate |].
        inversion Hstep; subst. reflexivity.
      - (* DeclInd *)
        destruct block as [| ci1 [| ci2 [| ci3 [| ci4 rest_b]]]]; try discriminate.
        + destruct ci1 as [| | | cv caps | |]; try discriminate.
          destruct (isReservedBasisName (cv_name cv)); [discriminate |].
          destruct (Env_find env (cv_name cv)); [discriminate |].
          destruct (checkSortTele defaultFuel env (cv_type cv)); [| discriminate].
          inversion Hstep; subst. reflexivity.
        + destruct ci1 as [| | | cv caps | |]; try discriminate.
          destruct ci2 as [| | | | | rcv majorIdx rulePrefix [| rl rules]]; try discriminate.
          destruct (isReservedBasisName (cv_name cv)); [discriminate |].
          destruct (Env_find env (cv_name cv)); [discriminate |].
          destruct (checkSortTele defaultFuel env (cv_type cv)); [| discriminate].
          destruct (isReservedBasisName (cv_name rcv)); [discriminate |].
          destruct (Env_find (mkEnv (CIInd cv caps :: env_consts env) (env_tables env)) (cv_name rcv));
            [discriminate |].
          inversion Hstep; subst. simpl in Hpc.
          destruct (checkClosedTypeAndVal defaultFuel
                      (mkEnv (CIInd cv caps :: env_consts env) (env_tables env))
                      (cv_type rcv) (rr_rhs rl));
            [reflexivity | discriminate].
        + destruct ci1 as [| | | cv caps | |]; try discriminate.
          destruct ci2 as [| | | | ccv numParams numFields | ? ? ? [| ? ?]]; try discriminate.
          destruct ci3 as [| | | | | rcv majorIdx rulePrefix [| rl rules]]; try discriminate.
          destruct (isReservedBasisName (cv_name cv)); [discriminate |].
          destruct (Env_find env (cv_name cv)); [discriminate |].
          destruct (checkSortTele defaultFuel env (cv_type cv)); [| discriminate].
          set (env1 := mkEnv (CIInd cv caps :: env_consts env) (env_tables env)) in *.
          destruct (isReservedBasisName (cv_name ccv)); [discriminate |].
          destruct (Env_find env1 (cv_name ccv)); [discriminate |].
          destruct (checkSortTele defaultFuel env1 (cv_type ccv)); [| discriminate].
          set (env2 := mkEnv (CICtor ccv numParams numFields :: env_consts env1) (env_tables env1)) in *.
          destruct (isReservedBasisName (cv_name rcv)); [discriminate |].
          destruct (Env_find env2 (cv_name rcv)); [discriminate |].
          inversion Hstep; subst. simpl in Hpc.
          destruct (checkClosedTypeAndVal defaultFuel env2 (cv_type rcv) (rr_rhs rl));
            [reflexivity | discriminate].
        + destruct ci1; try discriminate;
          destruct ci2 as [| | | | | ? ? ? [| ? ?]]; try discriminate;
          destruct ci3 as [| | | | | ? ? ? [| ? ?]]; discriminate.
      - (* DeclQuot *)
        destruct qk; try discriminate;
          (destruct (isReservedBasisName (cv_name cv)); [discriminate |];
           destruct (Env_find env (cv_name cv)); [discriminate |];
           destruct (checkSortTele defaultFuel env (cv_type cv)); [| discriminate];
           inversion Hstep; subst; reflexivity). }
    rewrite Hdecl. apply (IH Hgc_rest).
Qed.

Theorem checkDecls_implies_checkDeclsPure : forall (mode : CheckMode) (pins : NatOpPinSet)
    (ds : list Declaration) (env : Env),
  checkDecls mode pins ds = inr env ->
  checkDeclsPure mode pins ds = inr env.
Proof.
  intros mode pins ds env H.
  apply checkDecls_FullyChecked in H as [Hpins [pcs [Hrun Hgc]]].
  unfold checkDeclsPure. rewrite Hpins.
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
    try discriminate.
  - destruct (isReservedBasisName (cv_name cv)); [discriminate |].
    destruct (Env_find env (cv_name cv)); [discriminate |].
    inversion Hstep; subst; simpl; right; exact HIn.
  - destruct (isReservedBasisName (cv_name cv)); [discriminate |].
    destruct (Env_find env (cv_name cv)); [discriminate |].
    inversion Hstep; subst; simpl; right; exact HIn.
  - destruct (isReservedBasisName (cv_name cv)); [discriminate |].
    destruct (Env_find env (cv_name cv)); [discriminate |].
    inversion Hstep; subst; simpl; right; exact HIn.
  - destruct (Env_find env eqName); [discriminate |].
    destruct (Env_find env eqReflName); [discriminate |].
    destruct (Env_find env eqRecName); [discriminate |].
    inversion Hstep; subst; simpl; right; right; right; exact HIn.
  - destruct (Env_find env natName); [discriminate |].
    destruct (Env_find env natZeroName); [discriminate |].
    destruct (Env_find env natSuccName); [discriminate |].
    destruct (Env_find env natRecName); [discriminate |].
    inversion Hstep; subst; simpl; right; right; right; right; exact HIn.
  - destruct (Env_find env emptyName); [discriminate |].
    destruct (Env_find env emptyRecName); [discriminate |].
    inversion Hstep; subst; simpl; right; right; exact HIn.
  - destruct (Env_find env falseName); [discriminate |].
    destruct (Env_find env falseRecName); [discriminate |].
    inversion Hstep; subst; simpl; right; right; exact HIn.
  - destruct (Env_find env eqName) as [eqPin|]; [|discriminate].
    destruct (ci_eq_dec eqPin eqCI); [|discriminate].
    destruct (Env_find env quotName); [discriminate |].
    destruct (Env_find env quotMkName); [discriminate |].
    destruct (Env_find env quotLiftName); [discriminate |].
    destruct (Env_find env quotIndName); [discriminate |].
    destruct (Env_find env quotSoundName); [discriminate |].
    inversion Hstep; subst; simpl; right; right; right; right; right; exact HIn.
  - destruct block as [| ci1 [| ci2 [| ci3 [| ci4 rest_b]]]]; try discriminate.
    + destruct ci1 as [| | | cv caps | |]; try discriminate.
      destruct (isReservedBasisName (cv_name cv)); [discriminate |].
      destruct (Env_find env (cv_name cv)); [discriminate |].
      destruct (checkSortTele defaultFuel env (cv_type cv)); [| discriminate].
      inversion Hstep; subst; simpl; right; exact HIn.
    + destruct ci1 as [| | | cv caps | |]; try discriminate.
      destruct ci2 as [| | | | | rcv majorIdx rulePrefix [| rl rules]]; try discriminate.
      destruct (isReservedBasisName (cv_name cv)); [discriminate |].
      destruct (Env_find env (cv_name cv)); [discriminate |].
      destruct (checkSortTele defaultFuel env (cv_type cv)); [| discriminate].
      destruct (isReservedBasisName (cv_name rcv)); [discriminate |].
      destruct (Env_find (mkEnv (CIInd cv caps :: env_consts env) (env_tables env)) (cv_name rcv));
        [discriminate |].
      inversion Hstep; subst; simpl; right; right; exact HIn.
    + destruct ci1 as [| | | cv caps | |]; try discriminate.
      destruct ci2 as [| | | | ccv numParams numFields | ? ? ? [| ? ?]]; try discriminate.
      destruct ci3 as [| | | | | rcv majorIdx rulePrefix [| rl rules]]; try discriminate.
      destruct (isReservedBasisName (cv_name cv)); [discriminate |].
      destruct (Env_find env (cv_name cv)); [discriminate |].
      destruct (checkSortTele defaultFuel env (cv_type cv)); [| discriminate].
      set (env1 := mkEnv (CIInd cv caps :: env_consts env) (env_tables env)) in *.
      destruct (isReservedBasisName (cv_name ccv)); [discriminate |].
      destruct (Env_find env1 (cv_name ccv)); [discriminate |].
      destruct (checkSortTele defaultFuel env1 (cv_type ccv)); [| discriminate].
      set (env2 := mkEnv (CICtor ccv numParams numFields :: env_consts env1) (env_tables env1)) in *.
      destruct (isReservedBasisName (cv_name rcv)); [discriminate |].
      destruct (Env_find env2 (cv_name rcv)); [discriminate |].
      inversion Hstep; subst; simpl; right; right; right; exact HIn.
    + destruct ci1; try discriminate;
      destruct ci2 as [| | | | | ? ? ? [| ? ?]]; try discriminate;
      destruct ci3 as [| | | | | ? ? ? [| ? ?]]; discriminate.
  - destruct qk; try discriminate;
      (destruct (isReservedBasisName (cv_name cv)); [discriminate |];
       destruct (Env_find env (cv_name cv)); [discriminate |];
       destruct (checkSortTele defaultFuel env (cv_type cv)); [| discriminate];
       inversion Hstep; subst; simpl; right; exact HIn).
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
  apply checkDecls_FullyChecked in Hchk as [_ [pcs [Hrun _]]].
  exact (installRun_thmDecl_const mode ds Env_empty env pcs cv val Hrun HIn).
Qed.

(** ** 6. Direct-to-`Expr` NDJSON Export Parser & `jsonWithTheoremFalse` Byte Template
    Ported from:
    - ConLeche/Verify/Frontend/Digits.lean
    - ConLeche/Frontend/ExportC.lean
    - ConLeche/Frontend/Prepare.lean
    - ConLeche/Accepts.lean
    - ConLeche/Verify/Frontend/FalseLines.lean
    - ConLeche/Verify/Frontend/ApplyLine.lean
    - ConLeche/Verify/Frontend/FileFalse.lean
*)

Definition ByteArray : Type := list nat.

(** Builtin prelude basis declarations (`False`, `Empty`, `Eq`, `Nat`, `Quot`) *)
Definition builtinPreludeDecls : list Declaration :=
  [DeclBasis BasisFalse; DeclBasis BasisEmpty; DeclBasis BasisEq;
   DeclBasis BasisNat; DeclBasis BasisQuot].

Definition builtinPreludeE : KernelError + (list Declaration * NatOpPinSet) :=
  inr (builtinPreludeDecls, mkNatOpPinSet 0 (ESort LZero) (ESort LZero)).

(** ** 6a. Multi-Digit Decimal ASCII Rendering (`natToAscii`) and Parsing (`parseNat`)
    (`ConLeche/Verify/Frontend/Digits.lean`) *)

Definition isDigit (b : nat) : bool :=
  Nat.leb 48 b && Nat.leb b 57.

Fixpoint toDigits (fuel n : nat) : list nat :=
  match fuel with
  | 0 => []
  | S fuel' =>
    if Nat.ltb n 10 then [48 + n]
    else toDigits fuel' (n / 10) ++ [48 + (n mod 10)]
  end.

Definition natToAscii (n : nat) : list nat :=
  toDigits (S n) n.

Fixpoint digitsVal_go (acc : nat) (ds : list nat) : nat :=
  match ds with
  | [] => acc
  | d :: rest => digitsVal_go (acc * 10 + (d - 48)) rest
  end.

Definition digitsVal (ds : list nat) : nat :=
  digitsVal_go 0 ds.

Fixpoint takeDigits (bs : list nat) : list nat * list nat :=
  match bs with
  | [] => ([], [])
  | b :: rest =>
    if isDigit b then
      let (ds, rem) := takeDigits rest in (b :: ds, rem)
    else ([], b :: rest)
  end.

Definition parseNat (bs : list nat) : option (nat * list nat) :=
  let (ds, rem) := takeDigits bs in
  match ds with
  | [] => None
  | _ => Some (digitsVal ds, rem)
  end.

Theorem digitsVal_go_app : forall (ds1 ds2 : list nat) (acc : nat),
  digitsVal_go acc (ds1 ++ ds2) = digitsVal_go (digitsVal_go acc ds1) ds2.
Proof.
  induction ds1 as [| d ds1' IH]; intros ds2 acc; simpl; [reflexivity |].
  apply IH.
Qed.

Theorem toDigits_nonempty : forall (fuel n : nat),
  0 < fuel -> toDigits fuel n <> [].
Proof.
  intros [| fuel'] n Hlt; [lia |].
  simpl. destruct (Nat.ltb n 10).
  - discriminate.
  - intro Hnil. apply app_eq_nil in Hnil as [_ Hnil]. discriminate.
Qed.

Theorem isDigit_48_add : forall d : nat,
  d < 10 -> isDigit (48 + d) = true.
Proof.
  intros d Hd. unfold isDigit.
  apply andb_true_iff. split; apply Nat.leb_le; lia.
Qed.

Theorem toDigits_allDigits : forall (fuel n : nat),
  n < fuel -> forallb isDigit (toDigits fuel n) = true.
Proof.
  induction fuel as [| fuel' IH]; intros n Hlt; [lia |].
  cbn [toDigits]. destruct (Nat.ltb n 10) eqn:E.
  - apply Nat.ltb_lt in E. cbn [forallb].
    rewrite (isDigit_48_add n E). reflexivity.
  - apply Nat.ltb_ge in E.
    pose proof (Nat.div_mod n 10 ltac:(lia)) as Hdm.
    pose proof (Nat.mod_upper_bound n 10 ltac:(lia)) as Hmod.
    rewrite forallb_app, (IH (n / 10) ltac:(lia)).
    cbn [forallb andb].
    rewrite (isDigit_48_add (n mod 10) Hmod). reflexivity.
Qed.

Theorem toDigits_val : forall (fuel n : nat),
  n < fuel -> digitsVal (toDigits fuel n) = n.
Proof.
  induction fuel as [| fuel' IH]; intros n Hlt; [lia |].
  unfold digitsVal in *. cbn [toDigits].
  destruct (Nat.ltb n 10) eqn:E.
  - apply Nat.ltb_lt in E. cbn [digitsVal_go]. lia.
  - apply Nat.ltb_ge in E.
    pose proof (Nat.div_mod n 10 ltac:(lia)) as Hdm.
    pose proof (Nat.mod_upper_bound n 10 ltac:(lia)) as Hmod.
    rewrite digitsVal_go_app, (IH (n / 10) ltac:(lia)).
    cbn [digitsVal_go]. lia.
Qed.

Theorem takeDigits_app : forall (ds : list nat) (c : nat) (rem : list nat),
  forallb isDigit ds = true ->
  isDigit c = false ->
  takeDigits (ds ++ c :: rem) = (ds, c :: rem).
Proof.
  induction ds as [| d ds' IH]; intros c rem Hds Hc; simpl in *.
  - rewrite Hc. reflexivity.
  - apply andb_true_iff in Hds as [Hd Hds'].
    rewrite Hd, (IH c rem Hds' Hc). reflexivity.
Qed.

Theorem parseNat_natToAscii : forall (n c : nat) (rem : list nat),
  isDigit c = false ->
  parseNat (natToAscii n ++ c :: rem) = Some (n, c :: rem).
Proof.
  intros n c rem Hc.
  unfold parseNat, natToAscii.
  rewrite (takeDigits_app (toDigits (S n) n) c rem (toDigits_allDigits (S n) n ltac:(lia)) Hc).
  destruct (toDigits (S n) n) eqn:E.
  - exfalso. exact (toDigits_nonempty (S n) n ltac:(lia) E).
  - rewrite <- E, (toDigits_val (S n) n ltac:(lia)). reflexivity.
Qed.

(** ** 6b. Exact UTF-8 / ASCII Byte Templates (`ConLeche/Verify/Frontend/FalseLines.lean`) *)

(** Prefix for {"in": *)
Definition tpl_in : list nat := [123; 34; 105; 110; 34; 58].

(** Suffix for ,"str":{"pre":0,"str":"False"}} *)
Definition tpl_strFalse : list nat :=
  [44; 34; 115; 116; 114; 34; 58; 123; 34; 112; 114; 101; 34; 58; 48; 44; 34; 115; 116; 114;
   34; 58; 34; 70; 97; 108; 115; 101; 34; 125; 125].

(** Infix for ,"str":{"pre":0,"str":<quote> *)
Definition tpl_strPre0 : list nat :=
  [44; 34; 115; 116; 114; 34; 58; 123; 34; 112; 114; 101; 34; 58; 48; 44; 34; 115; 116; 114;
   34; 58; 34].

(** Suffix for "False"}} after tpl_strPre0 *)
Definition tpl_falseClose : list nat :=
  [70; 97; 108; 115; 101; 34; 125; 125].

(** Suffix for <quote>}} *)
Definition tpl_quoteClose : list nat := [34; 125; 125].

(** Prefix for {"ie": *)
Definition tpl_ie : list nat := [123; 34; 105; 101; 34; 58].

(** Infix for ,"const":{"name": *)
Definition tpl_constName : list nat :=
  [44; 34; 99; 111; 110; 115; 116; 34; 58; 123; 34; 110; 97; 109; 101; 34; 58].

(** Suffix for ,"us":[]}} *)
Definition tpl_usNil : list nat := [44; 34; 117; 115; 34; 58; 91; 93; 125; 125].

(** Prefix for {"thm":{"all":[ *)
Definition tpl_thmAll : list nat :=
  [123; 34; 116; 104; 109; 34; 58; 123; 34; 97; 108; 108; 34; 58; 91].

(** Infix for ],"levelParams":[],"name": *)
Definition tpl_lpsName : list nat :=
  [93; 44; 34; 108; 101; 118; 101; 108; 80; 97; 114; 97; 109; 115; 34; 58; 91; 93; 44; 34; 110;
   97; 109; 101; 34; 58].

(** Infix for ,"type": *)
Definition tpl_type : list nat := [44; 34; 116; 121; 112; 101; 34; 58].

(** Infix for ,"value": *)
Definition tpl_value : list nat := [44; 34; 118; 97; 108; 117; 101; 34; 58].

(** Suffix for }} *)
Definition tpl_close : list nat := [125; 125].

(** The four `lean4export` JSON template lines of `ConLeche/Accepts.lean` with multi-digit decimal ASCII indices:
    1. `{"in":i,"str":{"pre":0,"str":"False"}}`
    2. `{"ie":j,"const":{"name":i,"us":[]}}`
    3. `{"in":k,"str":{"pre":0,"str":"<name>"}}`
    4. `{"thm":{"all":[k],"levelParams":[],"name":k,"type":j,"value":v}}` *)
Definition line_nameFalse (i : nat) : list nat :=
  tpl_in ++ natToAscii i ++ tpl_strFalse.

Definition line_constFalse (j i : nat) : list nat :=
  tpl_ie ++ natToAscii j ++ tpl_constName ++ natToAscii i ++ tpl_usNil.

Definition line_nameThm (k nameId : nat) : list nat :=
  tpl_in ++ natToAscii k ++ tpl_strPre0 ++ natToAscii nameId ++ tpl_quoteClose.

Definition line_thm (k j v : nat) : list nat :=
  tpl_thmAll ++ natToAscii k ++ tpl_lpsName ++ natToAscii k ++
  tpl_type ++ natToAscii j ++ tpl_value ++ natToAscii v ++ tpl_close.

(** Byte-prefix matcher for JSON line scanning *)
Fixpoint stripPrefix (pfx bs : list nat) : option (list nat) :=
  match pfx, bs with
  | [], _ => Some bs
  | x :: pfx', y :: bs' => if Nat.eqb x y then stripPrefix pfx' bs' else None
  | _, [] => None
  end.

Theorem stripPrefix_nil_r : forall pfx : list nat,
  stripPrefix pfx pfx = Some [].
Proof.
  induction pfx as [| x pfx' IH]; simpl; [reflexivity |].
  rewrite Nat.eqb_refl. exact IH.
Qed.

Theorem stripPrefix_app_same : forall pfx rest : list nat,
  stripPrefix pfx (pfx ++ rest) = Some rest.
Proof.
  induction pfx as [| x pfx' IH]; intro rest; simpl; [reflexivity |].
  rewrite Nat.eqb_refl. apply IH.
Qed.

(** Scanned syntax record for a `lean4export` JSON line (`LineRec` in `ConLeche/Frontend/ExportC.lean`) *)
Inductive LineRec : Type :=
  | LRHeader
  | LRBlank
  | LRNameStr    (idx pre : nat) (component : list nat)
  | LRNameNum    (idx pre numVal : nat)
  | LRLevelSucc  (idx u : nat)
  | LRLevelMax   (idx a b : nat)
  | LRLevelIMax  (idx a b : nat)
  | LRLevelParam (idx n : nat)
  | LRExprBVar   (idx k : nat)
  | LRExprSort   (idx lvlIdx : nat)
  | LRExprConst  (idx nameIdx : nat) (us : list nat)
  | LRExprApp    (idx f a : nat)
  | LRExprLam    (idx ty bd : nat)
  | LRExprForall (idx ty bd : nat)
  | LRExprLet    (idx ty vl bd : nat)
  | LRExprProj   (idx tn ix s : nat)
  | LRExprNatVal (idx n : nat)
  | LRExprStrVal (idx : nat) (s : list nat)
  | LRDeclAxiom  (nameIdx typeIdx : nat)
  | LRDeclDefn   (nameIdx typeIdx valIdx : nat)
  | LRDeclThm    (nameIdx typeIdx valIdx : nat)
  | LRDeclOpaque (nameIdx typeIdx valIdx : nat)
  | LRDeclQuot   (qk : QuotKind) (nameIdx typeIdx : nat)
  | LRDeclInd    (numParams nameIdx typeIdx : nat).

(** Byte-level line scanner using multi-digit `parseNat` (`ConLeche/Verify/Frontend/FalseLines.lean`) *)
Definition scanLine (line : list nat) : KernelError + LineRec :=
  match stripPrefix tpl_in line with
  | Some rest0 =>
    match parseNat rest0 with
    | Some (i, rest1) =>
      match stripPrefix tpl_strPre0 rest1 with
      | Some rest2 =>
        match parseNat rest2 with
        | Some (nameId, rest3) =>
          match stripPrefix tpl_quoteClose rest3 with
          | Some [] => inr (LRNameStr i 0 (fst (takeDigits rest2)))
          | _ => inl ErrParseError
          end
        | None =>
          match stripPrefix tpl_falseClose rest2 with
          | Some [] => inr (LRNameStr i 0 [70; 97; 108; 115; 101])
          | _ => inl ErrParseError
          end
        end
      | None => inl ErrParseError
      end
    | None => inl ErrParseError
    end
  | None =>
    match stripPrefix tpl_ie line with
    | Some rest0 =>
      match parseNat rest0 with
      | Some (j, rest1) =>
        match stripPrefix tpl_constName rest1 with
        | Some rest2 =>
          match parseNat rest2 with
          | Some (i, rest3) =>
            match stripPrefix tpl_usNil rest3 with
            | Some [] => inr (LRExprConst j i [])
            | _ => inl ErrParseError
            end
          | None => inl ErrParseError
          end
        | None => inl ErrParseError
        end
      | None => inl ErrParseError
      end
    | None =>
      match stripPrefix tpl_thmAll line with
      | Some rest0 =>
        match parseNat rest0 with
        | Some (k1, rest1) =>
          match stripPrefix tpl_lpsName rest1 with
          | Some rest2 =>
            match parseNat rest2 with
            | Some (k2, rest3) =>
              if Nat.eqb k1 k2 then
                match stripPrefix tpl_type rest3 with
                | Some rest4 =>
                  match parseNat rest4 with
                  | Some (j, rest5) =>
                    match stripPrefix tpl_value rest5 with
                    | Some rest6 =>
                      match parseNat rest6 with
                      | Some (v, rest7) =>
                        match stripPrefix tpl_close rest7 with
                        | Some [] => inr (LRDeclThm k1 j v)
                        | _ => inl ErrParseError
                        end
                      | None => inl ErrParseError
                      end
                    | None => inl ErrParseError
                    end
                  | None => inl ErrParseError
                  end
                | None => inl ErrParseError
                end
              else inl ErrParseError
            | None => inl ErrParseError
            end
          | None => inl ErrParseError
          end
        | None => inl ErrParseError
        end
      | None =>
        match line with
        | [] => inr LRBlank
        | _ => inl ErrParseError
        end
      end
    end
  end.

Theorem parseNat_natToAscii_head : forall (n : nat) (rem : list nat),
  match rem with
  | [] => False
  | c :: _ => isDigit c = false
  end ->
  parseNat (natToAscii n ++ rem) = Some (n, rem).
Proof.
  intros n [| c rem'] H; [contradiction |].
  exact (parseNat_natToAscii n c rem' H).
Qed.

Theorem scanLine_nameFalse : forall i : nat,
  scanLine (line_nameFalse i) = inr (LRNameStr i 0 [70; 97; 108; 115; 101]).
Proof.
  intro i. unfold line_nameFalse, scanLine.
  rewrite stripPrefix_app_same.
  erewrite parseNat_natToAscii_head; [| reflexivity].
  assert (Hfalse : stripPrefix tpl_strPre0 tpl_strFalse = Some tpl_falseClose) by reflexivity.
  rewrite Hfalse. simpl. reflexivity.
Qed.

Theorem scanLine_nameThm : forall k nameId : nat,
  scanLine (line_nameThm k nameId) = inr (LRNameStr k 0 (natToAscii nameId)).
Proof.
  intros k nameId. unfold line_nameThm, scanLine.
  rewrite stripPrefix_app_same.
  erewrite parseNat_natToAscii_head; [| reflexivity].
  rewrite stripPrefix_app_same.
  erewrite parseNat_natToAscii_head; [| reflexivity].
  change (@inr KernelError LineRec (LRNameStr k 0 (fst (takeDigits (natToAscii nameId ++ tpl_quoteClose)))) = inr (LRNameStr k 0 (natToAscii nameId))).
  unfold tpl_quoteClose. rewrite takeDigits_app.
  - reflexivity.
  - unfold natToAscii; apply toDigits_allDigits; lia.
  - reflexivity.
Qed.

Theorem scanLine_constFalse : forall j i : nat,
  scanLine (line_constFalse j i) = inr (LRExprConst j i []).
Proof.
  intros j i. unfold line_constFalse, scanLine.
  cbn [stripPrefix Nat.eqb].
  rewrite stripPrefix_app_same.
  erewrite parseNat_natToAscii_head; [| reflexivity].
  rewrite stripPrefix_app_same.
  erewrite parseNat_natToAscii_head; [| reflexivity].
  simpl. reflexivity.
Qed.

Theorem scanLine_thm : forall k j v : nat,
  scanLine (line_thm k j v) = inr (LRDeclThm k j v).
Proof.
  intros k j v. unfold line_thm, scanLine.
  cbn [stripPrefix Nat.eqb].
  rewrite stripPrefix_app_same.
  erewrite parseNat_natToAscii_head; [| reflexivity].
  rewrite stripPrefix_app_same.
  erewrite parseNat_natToAscii_head; [| reflexivity].
  rewrite Nat.eqb_refl.
  rewrite stripPrefix_app_same.
  erewrite parseNat_natToAscii_head; [| reflexivity].
  rewrite stripPrefix_app_same.
  erewrite parseNat_natToAscii_head; [| reflexivity].
  simpl. reflexivity.
Qed.

(** Direct parse state `StateD` with single-assignment index tables (`ConLeche/Frontend/ExportC.lean`) *)
Fixpoint table_get {A : Type} (tbl : list (nat * A)) (idx : nat) : option A :=
  match tbl with
  | [] => None
  | (k, v) :: rest => if Nat.eqb k idx then Some v else table_get rest idx
  end.

Definition table_bound {A : Type} (tbl : list (nat * A)) (idx : nat) : bool :=
  match table_get tbl idx with
  | Some _ => true
  | None => false
  end.

Theorem table_get_insert_same : forall {A : Type} (tbl : list (nat * A)) (idx : nat) (v : A),
  table_get ((idx, v) :: tbl) idx = Some v.
Proof.
  intros A tbl idx v. simpl. rewrite Nat.eqb_refl. reflexivity.
Qed.

Theorem table_get_insert_keep : forall {A : Type} (tbl : list (nat * A)) (idx i : nat) (v w : A),
  table_bound tbl idx = false ->
  table_get tbl i = Some w ->
  table_get ((idx, v) :: tbl) i = Some w.
Proof.
  intros A tbl idx i v w Hbound Hget.
  unfold table_bound in Hbound. simpl.
  destruct (Nat.eqb idx i) eqn:E.
  - apply Nat.eqb_eq in E. subst idx. rewrite Hget in Hbound. discriminate.
  - exact Hget.
Qed.

Record StateD : Type := mkStateD {
  st_names  : list (nat * Name);
  st_levels : list (nat * Level);
  st_exprs  : list (nat * Expr);
  st_decls  : list Declaration
}.

Definition StateD_init : StateD :=
  mkStateD [(0, NAnon)] [(0, LZero)] [] [].

Fixpoint table_get_list {A : Type} (t : list (nat * A)) (indices : list nat) : option (list A) :=
  match indices with
  | [] => Some []
  | i :: rest =>
    match table_get t i, table_get_list t rest with
    | Some a, Some xs => Some (a :: xs)
    | _, _ => None
    end
  end.

Lemma table_get_list_spec : forall {A} (t : list (nat * A)) indices values,
  table_get_list t indices = Some values <->
  Forall2 (fun i x => table_get t i = Some x) indices values.
Proof.
  intros A t indices; induction indices as [|i rest IH]; intro values; simpl.
  - split; intro H; inversion H; subst; [constructor|reflexivity].
  - split.
    + destruct (table_get t i) as [x|] eqn:Hi;
        destruct (table_get_list t rest) as [xs|] eqn:Hr; intro E; try discriminate.
      inversion E; subst values. constructor; [exact Hi|apply IH; reflexivity].
    + intro H; inversion H as [|i' x rest' xs hhead htail]; subst.
      rewrite hhead, (proj2 (IH xs) htail); reflexivity.
Qed.

Definition applyLine (st : StateD) (lr : LineRec) : KernelError + StateD :=
  match lr with
  | LRHeader | LRBlank => inr st
  | LRNameStr i pre s =>
    if table_bound (st_names st) i then inl ErrParseError
    else match table_get (st_names st) pre with
         | Some pName =>
           inr (mkStateD ((i, NStr pName s) :: st_names st)
                         (st_levels st) (st_exprs st) (st_decls st))
         | None => inl ErrParseError
         end
  | LRNameNum i pre n =>
    if table_bound (st_names st) i then inl ErrParseError
    else match table_get (st_names st) pre with
         | Some pName =>
           inr (mkStateD ((i, NNum pName n) :: st_names st)
                         (st_levels st) (st_exprs st) (st_decls st))
         | None => inl ErrParseError
         end
  | LRLevelSucc i u =>
    if table_bound (st_levels st) i then inl ErrParseError
    else match table_get (st_levels st) u with
         | Some lv =>
           inr (mkStateD (st_names st) ((i, LSucc lv) :: st_levels st)
                         (st_exprs st) (st_decls st))
         | None => inl ErrParseError
         end
  | LRLevelMax i a b =>
    if table_bound (st_levels st) i then inl ErrParseError
    else match table_get (st_levels st) a, table_get (st_levels st) b with
         | Some la, Some lb =>
           inr (mkStateD (st_names st) ((i, LMax la lb) :: st_levels st)
                         (st_exprs st) (st_decls st))
         | _, _ => inl ErrParseError
         end
  | LRLevelIMax i a b =>
    if table_bound (st_levels st) i then inl ErrParseError
    else match table_get (st_levels st) a, table_get (st_levels st) b with
         | Some la, Some lb =>
           inr (mkStateD (st_names st) ((i, LIMax la lb) :: st_levels st)
                         (st_exprs st) (st_decls st))
         | _, _ => inl ErrParseError
         end
  | LRLevelParam i n =>
    if table_bound (st_levels st) i then inl ErrParseError
    else match table_get (st_names st) n with
         | Some nm =>
           inr (mkStateD (st_names st) ((i, LParam nm) :: st_levels st)
                         (st_exprs st) (st_decls st))
         | None => inl ErrParseError
         end
  | LRExprBVar j k =>
    if table_bound (st_exprs st) j then inl ErrParseError
    else inr (mkStateD (st_names st) (st_levels st)
                       ((j, EBVar k) :: st_exprs st) (st_decls st))
  | LRExprSort j u =>
    if table_bound (st_exprs st) j then inl ErrParseError
    else match table_get (st_levels st) u with
         | Some lv =>
           inr (mkStateD (st_names st) (st_levels st)
                         ((j, ESort lv) :: st_exprs st) (st_decls st))
         | None => inl ErrParseError
         end
  | LRExprConst j i us =>
    if table_bound (st_exprs st) j then inl ErrParseError
    else match table_get (st_names st) i, table_get_list (st_levels st) us with
         | Some nm, Some levels =>
           inr (mkStateD (st_names st) (st_levels st)
                         ((j, EConst nm levels) :: st_exprs st) (st_decls st))
         | _, _ => inl ErrParseError
         end
  | LRExprApp j f a =>
    if table_bound (st_exprs st) j then inl ErrParseError
    else match table_get (st_exprs st) f, table_get (st_exprs st) a with
         | Some ef, Some ea =>
           inr (mkStateD (st_names st) (st_levels st)
                         ((j, EApp ef ea) :: st_exprs st) (st_decls st))
         | _, _ => inl ErrParseError
         end
  | LRExprLam j ty bd =>
    if table_bound (st_exprs st) j then inl ErrParseError
    else match table_get (st_exprs st) ty, table_get (st_exprs st) bd with
         | Some ety, Some ebd =>
           inr (mkStateD (st_names st) (st_levels st)
                         ((j, ELam ety ebd) :: st_exprs st) (st_decls st))
         | _, _ => inl ErrParseError
         end
  | LRExprForall j ty bd =>
    if table_bound (st_exprs st) j then inl ErrParseError
    else match table_get (st_exprs st) ty, table_get (st_exprs st) bd with
         | Some ety, Some ebd =>
           inr (mkStateD (st_names st) (st_levels st)
                         ((j, EForall ety ebd) :: st_exprs st) (st_decls st))
         | _, _ => inl ErrParseError
         end
  | LRExprLet j ty vl bd =>
    if table_bound (st_exprs st) j then inl ErrParseError
    else match table_get (st_exprs st) ty, table_get (st_exprs st) vl, table_get (st_exprs st) bd with
         | Some ety, Some evl, Some ebd =>
           inr (mkStateD (st_names st) (st_levels st)
                         ((j, ELet ety evl ebd) :: st_exprs st) (st_decls st))
         | _, _, _ => inl ErrParseError
         end
  | LRExprProj j tn ix s =>
    if table_bound (st_exprs st) j then inl ErrParseError
    else match table_get (st_names st) tn, table_get (st_exprs st) s with
         | Some nm, Some es =>
           inr (mkStateD (st_names st) (st_levels st)
                         ((j, EProj nm ix es) :: st_exprs st) (st_decls st))
         | _, _ => inl ErrParseError
         end
  | LRExprNatVal j n =>
    if table_bound (st_exprs st) j then inl ErrParseError
    else inr (mkStateD (st_names st) (st_levels st)
                       ((j, ELit (LitNat n)) :: st_exprs st) (st_decls st))
  | LRExprStrVal j s =>
    if table_bound (st_exprs st) j then inl ErrParseError
    else inr (mkStateD (st_names st) (st_levels st)
                       ((j, ELit (LitStr s)) :: st_exprs st) (st_decls st))
  | LRDeclAxiom k j =>
    match table_get (st_names st) k, table_get (st_exprs st) j with
    | Some nm, Some ty =>
      inr (mkStateD (st_names st) (st_levels st) (st_exprs st)
                    (st_decls st ++ [DeclAxiom (mkConstantVal nm [] ty)]))
    | _, _ => inl ErrParseError
    end
  | LRDeclDefn k j v =>
    match table_get (st_names st) k, table_get (st_exprs st) j, table_get (st_exprs st) v with
    | Some nm, Some ty, Some vl =>
      inr (mkStateD (st_names st) (st_levels st) (st_exprs st)
                    (st_decls st ++ [DeclDefn (mkConstantVal nm [] ty) vl HintOpaque]))
    | _, _, _ => inl ErrParseError
    end
  | LRDeclThm k j v =>
    match table_get (st_names st) k, table_get (st_exprs st) j, table_get (st_exprs st) v with
    | Some nm, Some ty, Some vl =>
      inr (mkStateD (st_names st) (st_levels st) (st_exprs st)
                    (st_decls st ++ [DeclThm (mkConstantVal nm [] ty) vl]))
    | _, _, _ => inl ErrParseError
    end
  | LRDeclOpaque k j v =>
    match table_get (st_names st) k, table_get (st_exprs st) j, table_get (st_exprs st) v with
    | Some nm, Some ty, Some vl =>
      inr (mkStateD (st_names st) (st_levels st) (st_exprs st)
                    (st_decls st ++ [DeclOpaque (mkConstantVal nm [] ty) vl]))
    | _, _, _ => inl ErrParseError
    end
  | LRDeclQuot qk k j =>
    match table_get (st_names st) k, table_get (st_exprs st) j with
    | Some nm, Some ty =>
      inr (mkStateD (st_names st) (st_levels st) (st_exprs st)
                    (st_decls st ++ [DeclQuot qk (mkConstantVal nm [] ty)]))
    | _, _ => inl ErrParseError
    end
  | LRDeclInd nP k j =>
    match table_get (st_names st) k, table_get (st_exprs st) j with
    | Some nm, Some ty =>
      inr (mkStateD (st_names st) (st_levels st) (st_exprs st)
                    (st_decls st ++ [DeclInd [CIInd (mkConstantVal nm [] ty) defaultCaps] nP]))
    | _, _ => inl ErrParseError
    end
  end.

(** Monotonicity invariant `Keeps` across `applyLine` and `parseLines` (`ConLeche/Verify/Frontend/ApplyLine.lean`) *)
Definition Keeps (st st' : StateD) : Prop :=
  (forall i n, table_get (st_names st) i = Some n -> table_get (st_names st') i = Some n) /\
  (forall j e, table_get (st_exprs st) j = Some e -> table_get (st_exprs st') j = Some e) /\
  (forall d, In d (st_decls st) -> In d (st_decls st')).

Theorem Keeps_refl : forall st : StateD, Keeps st st.
Proof.
  intro st. unfold Keeps. repeat split; auto.
Qed.

Theorem Keeps_trans : forall {st1 st2 st3 : StateD},
  Keeps st1 st2 -> Keeps st2 st3 -> Keeps st1 st3.
Proof.
  intros st1 st2 st3 [Hn1 [He1 Hd1]] [Hn2 [He2 Hd2]].
  unfold Keeps. repeat split; auto.
Qed.

Theorem applyLine_keeps : forall (st st' : StateD) (lr : LineRec),
  applyLine st lr = inr st' -> Keeps st st'.
Proof.
  intros st st' lr H; destruct lr; simpl in H;
    repeat match goal with
    | [ H : (if ?b then _ else _) = inr _ |- _ ] =>
      destruct b eqn:?; [discriminate |]
    | [ H : match ?x with | _ => _ end = inr _ |- _ ] =>
      destruct x eqn:?; try discriminate
    end;
    inversion H; subst st'; unfold Keeps; simpl; repeat split; auto;
    try (intros ? ? Hget; eapply table_get_insert_keep; eassumption);
    try (intros d HIn; apply in_or_app; left; exact HIn).
Qed.

Theorem applyLine_nameFalse : forall (st st' : StateD) (i : nat),
  table_get (st_names st) 0 = Some NAnon ->
  applyLine st (LRNameStr i 0 [70; 97; 108; 115; 101]) = inr st' ->
  table_get (st_names st') i = Some falseName.
Proof.
  intros st st' i H0 H. simpl in H.
  destruct (table_bound (st_names st) i); [discriminate |].
  rewrite H0 in H. inversion H; subst st'. simpl.
  apply table_get_insert_same.
Qed.

Theorem applyLine_constFalse : forall (st st' : StateD) (j i : nat),
  table_get (st_names st) i = Some falseName ->
  applyLine st (LRExprConst j i []) = inr st' ->
  table_get (st_exprs st') j = Some (EConst falseName []).
Proof.
  intros st st' j i Hi H. simpl in H.
  destruct (table_bound (st_exprs st) j); [discriminate |].
  rewrite Hi in H. inversion H; subst st'. simpl.
  apply table_get_insert_same.
Qed.

Theorem applyLine_thmFalse : forall (st st' : StateD) (k j v : nat),
  table_get (st_exprs st) j = Some (EConst falseName []) ->
  applyLine st (LRDeclThm k j v) = inr st' ->
  exists (n : Name) (vl : Expr),
    In (DeclThm (mkConstantVal n [] (EConst falseName [])) vl) (st_decls st').
Proof.
  intros st st' k j v Hj H. simpl in H.
  destruct (table_get (st_names st) k) as [nm |]; [| discriminate].
  rewrite Hj in H.
  destruct (table_get (st_exprs st) v) as [vl |]; [| discriminate].
  inversion H; subst st'. simpl.
  exists nm, vl. apply in_or_app. right. left. reflexivity.
Qed.

(** Line-by-line fold `parseLines` (`ConLeche/Verify/Frontend/Lines.lean`) *)
Fixpoint parseLines (st : StateD) (lines : list (list nat)) : KernelError + StateD :=
  match lines with
  | [] => inr st
  | line :: rest =>
    match scanLine line with
    | inl err => inl err
    | inr lr =>
      match applyLine st lr with
      | inl err => inl err
      | inr st' => parseLines st' rest
      end
    end
  end.

Theorem parseLines_keeps : forall (lines : list (list nat)) (st st' : StateD),
  parseLines st lines = inr st' -> Keeps st st'.
Proof.
  induction lines as [| line rest IH]; intros st st' H; simpl in H.
  - inversion H; subst st'. apply Keeps_refl.
  - destruct (scanLine line) as [err | lr]; [discriminate |].
    destruct (applyLine st lr) as [err | st1] eqn:Happ; [discriminate |].
    exact (Keeps_trans (applyLine_keeps st st1 lr Happ) (IH st1 st' H)).
Qed.

Theorem parseLines_app : forall (ls1 ls2 : list (list nat)) (st stFinal : StateD),
  parseLines st (ls1 ++ ls2) = inr stFinal ->
  exists stMid : StateD,
    parseLines st ls1 = inr stMid /\ parseLines stMid ls2 = inr stFinal.
Proof.
  induction ls1 as [| line rest IH]; intros ls2 st stFinal H; simpl in *.
  - exists st. exact (conj eq_refl H).
  - destruct (scanLine line) as [err | lr]; [discriminate |].
    destruct (applyLine st lr) as [err | st1]; [discriminate |].
    exact (IH ls2 st1 stFinal H).
Qed.

(** Newline splitting over concatenated byte chunks (`ConLeche/Verify/Frontend/Chunks.lean`) *)
Fixpoint concatBytes (chunks : list ByteArray) : list nat :=
  match chunks with
  | [] => []
  | c :: rest => c ++ concatBytes rest
  end.

Fixpoint splitLines_go (cur : list nat) (bs : list nat) : list (list nat) :=
  match bs with
  | [] => [cur]
  | b :: rest =>
    if Nat.eqb b 10 then cur :: splitLines_go [] rest
    else splitLines_go (cur ++ [b]) rest
  end.

Definition splitLines (bs : list nat) : list (list nat) :=
  splitLines_go [] bs.

Definition noNewline (l : list nat) : bool :=
  forallb (fun b => negb (Nat.eqb b 10)) l.

Theorem splitLines_go_line : forall (l cur rest : list nat),
  noNewline l = true ->
  splitLines_go cur (l ++ 10 :: rest) = (cur ++ l) :: splitLines rest.
Proof.
  induction l as [| b l' IH]; intros cur rest Hnl; simpl in *.
  - rewrite app_nil_r. reflexivity.
  - apply andb_true_iff in Hnl as [Hb Hnl'].
    apply negb_true_iff in Hb. rewrite Hb.
    rewrite (IH (cur ++ [b]) rest Hnl').
    rewrite <- app_assoc. reflexivity.
Qed.

Theorem splitLines_line : forall (l rest : list nat),
  noNewline l = true ->
  splitLines (l ++ 10 :: rest) = l :: splitLines rest.
Proof.
  intros l rest Hnl. unfold splitLines at 1.
  exact (splitLines_go_line l [] rest Hnl).
Qed.

Fixpoint joinLines (ls : list (list nat)) (tail : list nat) : list nat :=
  match ls with
  | [] => tail
  | l :: rest => l ++ 10 :: joinLines rest tail
  end.

Theorem splitLines_joinLines : forall (ls : list (list nat)) (tail : list nat),
  forallb noNewline ls = true ->
  splitLines (joinLines ls tail) = ls ++ splitLines tail.
Proof.
  induction ls as [| l rest IH]; intros tail Hnl; simpl in *; [reflexivity |].
  apply andb_true_iff in Hnl as [Hl Hrest].
  rewrite (splitLines_line l _ Hl), (IH tail Hrest).
  reflexivity.
Qed.

Theorem noNewline_app : forall l1 l2 : list nat,
  noNewline l1 = true -> noNewline l2 = true -> noNewline (l1 ++ l2) = true.
Proof.
  intros l1 l2 H1 H2. unfold noNewline in *.
  rewrite forallb_app, H1, H2. reflexivity.
Qed.

Theorem isDigit_noNewline : forall b : nat,
  isDigit b = true -> negb (Nat.eqb b 10) = true.
Proof.
  intros b H. unfold isDigit in H.
  apply andb_true_iff in H as [H1 H2].
  apply Nat.leb_le in H1. apply Nat.leb_le in H2.
  apply negb_true_iff, Nat.eqb_neq. lia.
Qed.

Theorem forallb_isDigit_noNewline : forall ds : list nat,
  forallb isDigit ds = true -> noNewline ds = true.
Proof.
  induction ds as [| d ds' IH]; intro H; simpl in *; [reflexivity |].
  apply andb_true_iff in H as [Hd Hds'].
  rewrite (isDigit_noNewline d Hd), (IH Hds'). reflexivity.
Qed.

Theorem noNewline_natToAscii : forall n : nat,
  noNewline (natToAscii n) = true.
Proof.
  intro n. apply forallb_isDigit_noNewline, toDigits_allDigits. lia.
Qed.

Theorem noNewline_line_nameFalse : forall i : nat,
  noNewline (line_nameFalse i) = true.
Proof.
  intro i. unfold line_nameFalse.
  repeat apply noNewline_app; try reflexivity; apply noNewline_natToAscii.
Qed.

Theorem noNewline_line_constFalse : forall j i : nat,
  noNewline (line_constFalse j i) = true.
Proof.
  intros j i. unfold line_constFalse.
  repeat apply noNewline_app; try reflexivity; apply noNewline_natToAscii.
Qed.

Theorem noNewline_line_nameThm : forall k nameId : nat,
  noNewline (line_nameThm k nameId) = true.
Proof.
  intros k nameId. unfold line_nameThm.
  repeat apply noNewline_app; try reflexivity; apply noNewline_natToAscii.
Qed.

Theorem noNewline_line_thm : forall k j v : nat,
  noNewline (line_thm k j v) = true.
Proof.
  intros k j v. unfold line_thm.
  repeat apply noNewline_app; try reflexivity; apply noNewline_natToAscii.
Qed.

(** Streaming chunk parser (`parseChunks` in `ConLeche/Frontend/ExportC.lean`) *)
Definition parseChunks (chunks : list ByteArray) : KernelError + list Declaration :=
  match parseLines StateD_init (splitLines (concatBytes chunks)) with
  | inl err => inl err
  | inr st => inr (st_decls st)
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

(** `jsonWithTheoremFalse chunks` (`ConLeche/Accepts.lean` & `ConLeche/Verify/Frontend/FileFalse.lean`):
    The concatenation of `chunks` matches the 4-line `lean4export` JSON template declaring a theorem of `False` *)
Definition jsonWithTheoremFalse (chunks : list ByteArray) : Prop :=
  exists (before between1 between2 between3 : list (list nat))
         (after : list nat) (i j k v nameId : nat),
    forallb noNewline before = true /\
    forallb noNewline between1 = true /\
    forallb noNewline between2 = true /\
    forallb noNewline between3 = true /\
    concatBytes chunks =
      joinLines before
        (line_nameFalse i ++ 10 ::
         joinLines between1
           (line_constFalse j i ++ 10 ::
            joinLines between2
              (line_nameThm k nameId ++ 10 ::
               joinLines between3
                 (line_thm k j v ++ 10 :: after)))).

Theorem parseLines_cons : forall (line : list nat) (rest : list (list nat))
    (st stFinal : StateD) (lr : LineRec),
  scanLine line = inr lr ->
  parseLines st (line :: rest) = inr stFinal ->
  exists st' : StateD,
    applyLine st lr = inr st' /\ parseLines st' rest = inr stFinal.
Proof.
  intros line rest st stFinal lr Hscan Hpl.
  simpl in Hpl. rewrite Hscan in Hpl.
  destruct (applyLine st lr) as [err | st']; [discriminate |].
  exists st'. exact (conj eq_refl Hpl).
Qed.

(** Line-level template walk (`parseLines_template` in `ConLeche/Verify/Frontend/FileFalse.lean:L103`) *)
Theorem parseLines_template :
  forall (before between1 between2 between3 after : list (list nat))
         (i j k v nameId : nat) (st stFinal : StateD),
    table_get (st_names st) 0 = Some NAnon ->
    parseLines st
      (before ++ line_nameFalse i ::
       between1 ++ line_constFalse j i ::
       between2 ++ line_nameThm k nameId ::
       between3 ++ line_thm k j v :: after) = inr stFinal ->
    exists (n : Name) (vl : Expr),
      In (DeclThm (mkConstantVal n [] (EConst falseName [])) vl) (st_decls stFinal).
Proof.
  intros before between1 between2 between3 after i j k v nameId st stFinal H0 Hpl.
  (* 1. Walk across `before` *)
  destruct (parseLines_app before _ st stFinal Hpl) as [st1 [Hbef Hpl1]].
  pose proof (proj1 (parseLines_keeps before st st1 Hbef) 0 NAnon H0) as H0_st1.
  (* 2. Scan & apply `line_nameFalse i` *)
  destruct (parseLines_cons (line_nameFalse i) _ st1 stFinal (LRNameStr i 0 [70; 97; 108; 115; 101])
              (scanLine_nameFalse i) Hpl1) as [st2 [Hline1 Hpl1']].
  pose proof (applyLine_nameFalse st1 st2 i H0_st1 Hline1) as Hi_st2.
  (* 3. Walk across `between1` *)
  destruct (parseLines_app between1 _ st2 stFinal Hpl1') as [st3 [Hbet1 Hpl2]].
  pose proof (proj1 (parseLines_keeps between1 st2 st3 Hbet1) i falseName Hi_st2) as Hi_st3.
  (* 4. Scan & apply `line_constFalse j i` *)
  destruct (parseLines_cons (line_constFalse j i) _ st3 stFinal (LRExprConst j i [])
              (scanLine_constFalse j i) Hpl2) as [st4 [Hline2 Hpl2']].
  pose proof (applyLine_constFalse st3 st4 j i Hi_st3 Hline2) as Hj_st4.
  (* 5. Walk across `between2`, `line_nameThm k nameId`, and `between3` *)
  destruct (parseLines_app between2 _ st4 stFinal Hpl2') as [st5 [Hbet2 Hpl3]].
  pose proof (proj1 (proj2 (parseLines_keeps between2 st4 st5 Hbet2)) j (EConst falseName []) Hj_st4) as Hj_st5.
  destruct (parseLines_cons (line_nameThm k nameId) _ st5 stFinal (LRNameStr k 0 (natToAscii nameId))
              (scanLine_nameThm k nameId) Hpl3) as [st6 [Hline3 Hpl3']].
  pose proof (proj1 (proj2 (applyLine_keeps st5 st6 _ Hline3)) j (EConst falseName []) Hj_st5) as Hj_st6.
  destruct (parseLines_app between3 _ st6 stFinal Hpl3') as [st7 [Hbet3 Hpl4]].
  pose proof (proj1 (proj2 (parseLines_keeps between3 st6 st7 Hbet3)) j (EConst falseName []) Hj_st6) as Hj_st7.
  (* 6. Scan & apply `line_thm k j v` *)
  destruct (parseLines_cons (line_thm k j v) _ st7 stFinal (LRDeclThm k j v)
              (scanLine_thm k j v) Hpl4) as [st8 [Hline4 Hpl4']].
  destruct (applyLine_thmFalse st7 st8 k j v Hj_st7 Hline4) as [n [vl Hmem_st8]].
  (* 7. Walk across `after` *)
  pose proof (proj2 (proj2 (parseLines_keeps after st8 stFinal Hpl4')) _ Hmem_st8) as Hmem_final.
  exists n, vl. exact Hmem_final.
Qed.

(** Main frontend theorem (`parseChunks_jsonWithTheoremFalse` in `ConLeche/Verify/Frontend/FileFalse.lean:L160`) *)
Theorem parseChunks_jsonWithTheoremFalse : forall (chunks : list ByteArray) (ds : list Declaration),
  jsonWithTheoremFalse chunks ->
  parseChunks chunks = inr ds ->
  exists (n : Name) (v : Expr),
    In (DeclThm (mkConstantVal n [] (EConst falseName [])) v) ds.
Proof.
  intros chunks ds [before [between1 [between2 [between3 [after [i [j [k [v [nameId [Hb [Hb1 [Hb2 [Hb3 Hbytes]]]]]]]]]]]]]] Hparse.
  unfold parseChunks in Hparse.
  rewrite Hbytes in Hparse.
  rewrite (splitLines_joinLines before _ Hb) in Hparse.
  rewrite (splitLines_line (line_nameFalse i) _ (noNewline_line_nameFalse i)) in Hparse.
  rewrite (splitLines_joinLines between1 _ Hb1) in Hparse.
  rewrite (splitLines_line (line_constFalse j i) _ (noNewline_line_constFalse j i)) in Hparse.
  rewrite (splitLines_joinLines between2 _ Hb2) in Hparse.
  rewrite (splitLines_line (line_nameThm k nameId) _ (noNewline_line_nameThm k nameId)) in Hparse.
  rewrite (splitLines_joinLines between3 _ Hb3) in Hparse.
  rewrite (splitLines_line (line_thm k j v) _ (noNewline_line_thm k j v)) in Hparse.
  destruct (parseLines StateD_init
              (before ++ line_nameFalse i ::
               between1 ++ line_constFalse j i ::
               between2 ++ line_nameThm k nameId ::
               between3 ++ line_thm k j v :: splitLines after)) as [err | stFinal] eqn:Hpl;
    [discriminate |].
  inversion Hparse; subst ds.
  exact (parseLines_template before between1 between2 between3 (splitLines after)
           i j k v nameId StateD_init stFinal eq_refl Hpl).
Qed.
