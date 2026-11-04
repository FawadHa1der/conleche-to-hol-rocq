(** Actual indexed proposition readers. Visibility and projection-table
    gates use FEnv lookups, including under restrictTo; they never inspect
    the unrestricted backing environment. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare IotaExecution PropRead SourceIndex.
Import ListNotations.
Unset Implicit Arguments.
Module CachedPropRead.
Import UniverseCompare PropRead.
Fixpoint unwrapIdDefs fe fuel e := match fuel with
  | 0 => e
  | S fuel => match getAppFn e with
    | EConst c _ => match SourceIndex.find fe c with
      | Some (CIDefn _ v _) => match lamProj 0 v with
        | Some (k,j) => let args := getAppArgs e in
          if (k <=? length args) && (length args =? k)
          then unwrapIdDefs fe fuel (nth (k-1-j) args e) else e
        | None => e end
      | _ => e end
    | _ => e end end.
Fixpoint peelPisW fe k e := match k with
  | 0 => Some (unwrapIdDefs fe 4 e)
  | S k => match e with
    | EForall _ b => peelPisW fe k b
    | _ => match unwrapIdDefs fe 4 e with EForall _ b => peelPisW fe k b | _ => None end end end.
Definition headTypePW fe root d e n := match e with
  | EConst c us => match SourceIndex.find fe c with
    | Some ci => let cv := toConstantVal ci in
      if length us =? length (cv_lparams cv)
      then option_map (substPW (cv_lparams cv) us) (residualPW (peelPisW fe n (cv_type cv)))
      else None
    | None => None end
  | EFVar _ ty => residualPW (peelPisW fe n ty)
  | EBVar i => if i <? d then match binderDom (d-1-i) root with
    | Some D => residualPW (peelPisW fe n D) | None => None end else None
  | _ => None end.
Fixpoint typeSortPWGo fe root T d := match T with
  | EForall _ b => typeSortPWGo fe root b (S d)
  | ESort _ => Some Never
  | R => headTypePW fe root d (getAppFn R) (numArgs R) end.
Definition typeSortPW fe T := typeSortPWGo fe T T 0.
Definition headProofPW fe e := match e with
  | EConst c us => match SourceIndex.find fe c with
    | Some ci => let cv := toConstantVal ci in
      if length us =? length (cv_lparams cv)
      then option_map (substPW (cv_lparams cv) us) (typeSortPW fe (cv_type cv)) else None
    | None => None end
  | EFVar _ ty => typeSortPW fe ty
  | ESort _ | EForall _ _ | ELit _ => Some Never
  | EProj sn i _ => match SourceIndex.findTable fe sn with
    | Some tbl => if i <? pt_numFields tbl then
      match typeSortPW fe (pe_body (ProjTable_entry tbl i)) with
      | Some pw => if isNever pw then Some pw else None | None => None end else None
    | None => None end
  | _ => None end.
Fixpoint proofPW fe e := match e with
  | ELam _ b | ELet _ _ b => proofPW fe b | EApp f _ => proofPW fe f
  | h => headProofPW fe h end.
Definition notProofFast fe a := match proofPW fe a with Some pw => negb (isProp pw) | None => false end.
Definition isProofFast fe a := match proofPW fe a with Some pw => isProp pw | None => false end.
Section Correspondence.
Variables(fe:SourceIndex.Indexed)(env:Env).
Hypothesis lookup:forall n,SourceIndex.find fe n=Env_find env n.
Hypothesis tables:forall n,SourceIndex.findTable fe n=Env_findTable env n.
Lemma unwrap:forall fuel e,unwrapIdDefs fe fuel e=PropRead.unwrapIdDefs env fuel e.
Proof.
  induction fuel;intro e;[reflexivity|];cbn[unwrapIdDefs PropRead.unwrapIdDefs].
  destruct(getAppFn e);try reflexivity;rewrite lookup.
  destruct(Env_find env n)as[ci|];[destruct ci|];try reflexivity.
  destruct(lamProj 0 value)as[[k j]|];[|reflexivity].
  destruct((k<=?length(getAppArgs e))&&(length(getAppArgs e)=?k));[apply IHfuel|reflexivity].
Qed.
Lemma peel:forall k e,peelPisW fe k e=PropRead.peelPisW env k e.
Proof.
  induction k;intro e;[cbn[peelPisW PropRead.peelPisW];rewrite unwrap;reflexivity|].
  destruct e;cbn[peelPisW PropRead.peelPisW];try apply IHk.
  all:rewrite unwrap;destruct(PropRead.unwrapIdDefs env 4 _);try reflexivity;apply IHk.
Qed.
Lemma head_type:forall root d e n,headTypePW fe root d e n=PropRead.headTypePW env root d e n.
Proof.
  intros;unfold headTypePW,PropRead.headTypePW;destruct e;try reflexivity.
  - destruct(n0<?d);[|reflexivity];destruct(binderDom(d-1-n0)root);[rewrite peel|];reflexivity.
  - rewrite peel;reflexivity.
  - rewrite lookup;destruct(Env_find env n0);[rewrite peel|];reflexivity.
Qed.
Lemma type_sort_go:forall T root d,typeSortPWGo fe root T d=PropRead.typeSortPWGo env root T d.
Proof.
  induction T;intros;cbn[typeSortPWGo PropRead.typeSortPWGo];try apply head_type;try reflexivity;apply IHT2.
Qed.
Lemma type_sort:forall T,typeSortPW fe T=PropRead.typeSortPW env T.
Proof. intro;apply type_sort_go. Qed.
Lemma head_proof:forall e,headProofPW fe e=PropRead.headProofPW env e.
Proof.
  intro;destruct e;cbn[headProofPW PropRead.headProofPW];try reflexivity;try apply type_sort.
  - rewrite lookup;destruct(Env_find env n);[rewrite type_sort|];reflexivity.
  - rewrite tables;destruct(Env_findTable env n);[rewrite type_sort|];reflexivity.
Qed.
Lemma proof:forall e,proofPW fe e=PropRead.proofPW env e.
Proof.
  induction e;cbn[proofPW PropRead.proofPW];try apply head_proof;try assumption.
Qed.
Theorem fast_queries:forall e,notProofFast fe e=PropRead.notProofFast env e /\
  isProofFast fe e=PropRead.isProofFast env e.
Proof. intro;unfold notProofFast,isProofFast,PropRead.notProofFast,PropRead.isProofFast;rewrite proof;auto. Qed.
End Correspondence.
End CachedPropRead.
Print Assumptions CachedPropRead.fast_queries.
