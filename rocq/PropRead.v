(** The pinned PropRead.lean head-symbol readers, including the bounded
    identity-wrapper unfolding and the projection's negative-only arm. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare IotaExecution.
Import ListNotations.
Unset Implicit Arguments.
Module PropRead.
Import UniverseCompare.
Fixpoint binderDom k e := match k,e with
  | 0,EForall A _ => Some A | S k,EForall _ b => binderDom k b | _,_ => None end.
Fixpoint numArgs e := match e with EApp f _ => S (numArgs f) | _ => 0 end.
Definition residualPW e := match e with Some (ESort u) => Some (zeronessOf u) | _ => None end.
Fixpoint lamProj k e := match e with
  | ELam _ b => lamProj (S k) b | EBVar j => if j <? k then Some (k,j) else None | _ => None end.
Fixpoint unwrapIdDefs env fuel e := match fuel with
  | 0 => e
  | S fuel => match getAppFn e with
    | EConst c _ => match Env_find env c with
      | Some (CIDefn _ v _) => match lamProj 0 v with
        | Some (k,j) => let args := getAppArgs e in
          if (k <=? length args) && (length args =? k)
          then unwrapIdDefs env fuel (nth (k-1-j) args e) else e
        | None => e end
      | _ => e end
    | _ => e end end.
Fixpoint peelPisW env k e := match k with
  | 0 => Some (unwrapIdDefs env 4 e)
  | S k => match e with
    | EForall _ b => peelPisW env k b
    | _ => match unwrapIdDefs env 4 e with EForall _ b => peelPisW env k b | _ => None end end end.
Definition headTypePW env root d e n := match e with
  | EConst c us => match Env_find env c with
    | Some ci => let cv := toConstantVal ci in
      if length us =? length (cv_lparams cv)
      then option_map (substPW (cv_lparams cv) us) (residualPW (peelPisW env n (cv_type cv)))
      else None
    | None => None end
  | EFVar _ ty => residualPW (peelPisW env n ty)
  | EBVar i => if i <? d then match binderDom (d-1-i) root with
    | Some D => residualPW (peelPisW env n D) | None => None end else None
  | _ => None end.
Fixpoint typeSortPWGo env root T d := match T with
  | EForall _ b => typeSortPWGo env root b (S d)
  | ESort _ => Some Never
  | R => headTypePW env root d (getAppFn R) (numArgs R) end.
Definition typeSortPW env T := typeSortPWGo env T T 0.
Definition headProofPW env e := match e with
  | EConst c us => match Env_find env c with
    | Some ci => let cv := toConstantVal ci in
      if length us =? length (cv_lparams cv)
      then option_map (substPW (cv_lparams cv) us) (typeSortPW env (cv_type cv)) else None
    | None => None end
  | EFVar _ ty => typeSortPW env ty
  | ESort _ | EForall _ _ | ELit _ => Some Never
  | EProj sn i _ => match Env_findTable env sn with
    | Some tbl => if i <? pt_numFields tbl then
      match typeSortPW env (pe_body (ProjTable_entry tbl i)) with
      | Some pw => if isNever pw then Some pw else None | None => None end else None
    | None => None end
  | _ => None end.
Fixpoint proofPW env e := match e with
  | ELam _ b | ELet _ _ b => proofPW env b | EApp f _ => proofPW env f
  | h => headProofPW env h end.
Definition isProp pw := match pw with IfAllZero [] => true | _ => false end.
Definition notProofFast env a := match proofPW env a with Some pw => negb (isProp pw) | None => false end.
Definition isProofFast env a := match proofPW env a with Some pw => isProp pw | None => false end.
Theorem fast_arms_exclusive : forall env e,
  notProofFast env e && isProofFast env e = false.
Proof.
  intros; unfold notProofFast,isProofFast; destruct (proofPW env e); [destruct (isProp p)|]; reflexivity.
Qed.
Theorem positive_datum_always_zero : forall pw,
  isProp pw = true -> forall phi, holds phi pw = true.
Proof. intros [|[|p ps]] h phi; try discriminate; reflexivity. Qed.
Theorem unknown_datum_falls_back : forall env e,
  proofPW env e = None -> notProofFast env e = false /\ isProofFast env e = false.
Proof. intros; unfold notProofFast,isProofFast; rewrite H; auto. Qed.
Theorem projection_never_positive : forall env S i e, isProofFast env (EProj S i e) = false.
Proof.
  intros; unfold isProofFast; cbn [proofPW headProofPW].
  destruct (Env_findTable env S); [|reflexivity]. destruct (i <? pt_numFields p); [|reflexivity].
  destruct (typeSortPW env (pe_body (ProjTable_entry p i))) as [pw|]; [destruct pw|]; reflexivity.
Qed.
End PropRead.
Print Assumptions PropRead.projection_never_positive.
