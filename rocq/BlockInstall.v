(** Executable former and constructor stages of the uniform block installer.
    Source: CheckerBase.lean; Inductives/{SumInstall,BlockInstall}.lean.
    The four operations are the source's CheckerOps, not semantic witnesses.
    Error payloads identify the failed source guard; display strings are left
    to the frontend. Positivity and generated recursors are separate stages. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockParts CoreLiteralGuards.
Import ListNotations.
Unset Implicit Arguments.
Module BlockInstallation.
Module B := InductiveBlocks.
Inductive ErrorKind := Invalid | Unsupported | Internal | Exhausted.
Inductive ErrorSite := DuplicateName | ReservedName | DuplicateLevels | LooseVariable
  | FreeVariable | UndeclaredLevel | UnresolvedConstant | FormerTelescope
  | FormerSort | DomainIndex | ParameterMismatch | UniverseMismatch | NoFormer
  | FieldIndex | FieldUniverse | LargePropElimination | CtorTelescope
  | CtorReturn | CtorOpenReturn | FieldResolution | IndexResolution
  | NonValidOccurrence | NegativeOccurrence | PositivityFuel | MissingContainer
  | ContainerLevels | ContainerParameters | ContainerSort | ContainerIndex
  | DependentRecursiveField | ActiveContainer | ContainerLocalVariable | ContainerArity
  | MissingHole | UniformOccurrence
  | CoreReductionUnsupported | NativeNatUnsupported | CoreWhnfLoopFuel.
Record BlockError := mkBlockError { errorKind : ErrorKind; errorSite : ErrorSite }.
Definition Result A := (BlockError + A)%type.
Definition ret {A} (a : A) : Result A := inr a.
Definition bind {A B} (r : Result A) (f : A -> Result B) : Result B :=
  match r with inl e => inl e | inr x => f x end.
Definition fail {A} kind site : Result A := inl (mkBlockError kind site).
Definition guard (b : bool) kind site : Result unit := if b then ret tt else fail kind site.
Definition unwrap {A} kind site (o : option A) : Result A :=
  match o with Some a => ret a | None => fail kind site end.
Definition liftFueled site (o : option bool) : Result bool := unwrap Exhausted site o.
Notation "x <- a ;; b" := (bind a (fun x => b)) (at level 100, a at next level, right associativity).
Notation "a ;; b" := (bind a (fun _ => b)) (at level 100, right associativity).
Record CheckerOps := mkCheckerOps {
  opInfer : Env -> nat -> Expr -> Result Expr;
  opDefEq : Env -> nat -> Expr -> Expr -> Result bool;
  opEnsureSort : Env -> nat -> Expr -> Result Level;
  opWhnf : Env -> nat -> Expr -> Result Expr
}.
Definition isSome {A} (o : option A) := match o with Some _ => true | None => false end.
Definition resolved env n := isSome (Env_find env n).
Fixpoint constsResolve env e :=
  match e with
  | EBVar _ | ESort _ => true
  | EConst n _ => resolved env n
  | EFVar _ ty => constsResolve env ty
  | EApp a b | ELam a b | EForall a b => constsResolve env a && constsResolve env b
  | ELet ty v b => constsResolve env ty && constsResolve env v && constsResolve env b
  | EProj s _ e => resolved env s && constsResolve env e
  | ELit (LitNat _) => forallb (resolved env) [natName;natZeroName;natSuccName]
  | ELit (LitStr _) => forallb (resolved env) B.litGuardNames end.
Definition fvarTypeD e := match e with EFVar _ ty => ty | _ => e end.
Fixpoint abstract1 e d k :=
  match e with
  | EFVar i ty => if i =? d then EBVar k else EFVar i ty
  | EApp a b => EApp (abstract1 a d k) (abstract1 b d k)
  | ELam a b => ELam (abstract1 a d k) (abstract1 b d (S k))
  | EForall a b => EForall (abstract1 a d k) (abstract1 b d (S k))
  | ELet ty v b => ELet (abstract1 ty d k) (abstract1 v d k) (abstract1 b d (S k))
  | EProj s i e => EProj s i (abstract1 e d k)
  | _ => e end.
(** Upstream instantiate1 treats free-variable annotations as leaves and does
    not lift its replacement; checker call sites supply bound-variable-closed
    replacements. This deliberately does not use the legacy [inst0]. *)
Fixpoint instantiate1 e v d :=
  match e with
  | EBVar i => if i =? d then v else if d <? i then EBVar (i-1) else EBVar i
  | EApp a b => EApp (instantiate1 a v d) (instantiate1 b v d)
  | ELam a b => ELam (instantiate1 a v d) (instantiate1 b v (S d))
  | EForall a b => EForall (instantiate1 a v d) (instantiate1 b v (S d))
  | ELet ty val b => ELet (instantiate1 ty v d) (instantiate1 val v d) (instantiate1 b v (S d))
  | EProj s i e => EProj s i (instantiate1 e v d)
  | _ => e end.
Fixpoint instantiateLevels ks us e :=
  match e with
  | EFVar i ty => EFVar i (instantiateLevels ks us ty)
  | ESort u => ESort (UniverseCompare.subst ks us u)
  | EConst c vs => EConst c (map (UniverseCompare.subst ks us) vs)
  | EApp a b => EApp (instantiateLevels ks us a) (instantiateLevels ks us b)
  | ELam a b => ELam (instantiateLevels ks us a) (instantiateLevels ks us b)
  | EForall a b => EForall (instantiateLevels ks us a) (instantiateLevels ks us b)
  | ELet ty v b => ELet (instantiateLevels ks us ty) (instantiateLevels ks us v) (instantiateLevels ks us b)
  | EProj s i e => EProj s i (instantiateLevels ks us e)
  | _ => e end.
Fixpoint closeTelescope bs i body :=
  match bs with [] => body | dom::rest => EForall dom (abstract1 (closeTelescope rest (S i) body) i 0) end.
Fixpoint openPisAtFvars n e i : option (list Expr * Expr) :=
  match n,e with
  | 0,_ => Some ([],e)
  | S n,EForall dom body => option_map (fun q => (EFVar i dom :: fst q,snd q))
      (openPisAtFvars n (instantiate1 body (EFVar i dom) 0) (S i))
  | _,_ => None end.
(** Source unresolvedConstsErrorL: an unsupported string literal declines
    before the sorryAx/unknown-constant distinction. *)
Definition unresolvedConstsKind env e :=
  if (negb (CoreLiteralGuards.strLitSupported env) && CoreLiteralGuards.hasStrLit e) ||
    B.mentionsAnyConst [sorryAxName] e then Unsupported else Invalid.
Definition checkConstantVal ops env cv : Result unit :=
  guard (negb (isSome (Env_find env (cv_name cv)))) Invalid DuplicateName ;;
  guard (negb (Name_mem (cv_name cv) reservedBasisNames)) Invalid ReservedName ;;
  guard (Name_nodup (cv_lparams cv)) Invalid DuplicateLevels ;;
  guard (looseBVarsBounded 0 (cv_type cv)) Invalid LooseVariable ;;
  guard (negb (hasFvar (cv_type cv))) Invalid FreeVariable ;;
  guard (allLevelParamsDefined (cv_lparams cv) (cv_type cv)) Invalid UndeclaredLevel ;;
  guard (constsResolve env (cv_type cv))
    (unresolvedConstsKind env (cv_type cv)) UnresolvedConstant ;;
  st <- opInfer ops env 0 (cv_type cv) ;;
  opEnsureSort ops env 0 st ;; ret tt.
Fixpoint whnfTelescope ops env i n e : Result (list Expr * Level) :=
  match n with
  | 0 => e' <- opWhnf ops env i e ;;
      match e' with ESort s => ret ([],s) | _ => fail Invalid FormerSort end
  | S n => e' <- opWhnf ops env i e ;;
      match e' with EForall dom body =>
        q <- whnfTelescope ops env (S i) n (instantiate1 body (EFVar i dom) 0) ;; ret (dom::fst q,snd q)
      | _ => fail Invalid FormerTelescope end end.
Definition checkSumTele ops env cv n cv0 : Result (ConstantVal * Level) :=
  match B.stripPis n (cv_type cv0) with
  | Some (_,ESort s) => ret (cv0,s)
  | _ => q <- whnfTelescope ops env 0 n (cv_type cv0) ;;
    let cv' := mkConstantVal (cv_name cv) (cv_lparams cv) (closeTelescope (fst q) 0 (ESort (snd q))) in
    checkConstantVal ops env cv' ;; ret (cv',snd q) end.
Definition checkBlockTele ops env np ms : Result (ConstantVal * Level) :=
  checkConstantVal ops env (B.ms_cvT ms) ;;
  q <- checkSumTele ops env (B.ms_cvT ms) (np+B.ms_nIdx ms) (B.ms_cvT ms) ;;
  t <- unwrap Internal FormerTelescope (B.stripPis (np+B.ms_nIdx ms) (cv_type (fst q))) ;;
  match snd t with
  | ESort s => guard (Level_eqb s (snd q)) Internal FormerSort ;; ret q
  | _ => fail Internal FormerSort end.
Fixpoint checkBlockTeles ops env np members : Result (list (ConstantVal * Level)) :=
  match members with [] => ret [] | ms::rest =>
    q <- checkBlockTele ops env np ms ;; qs <- checkBlockTeles ops env np rest ;; ret (q::qs) end.
Fixpoint checkDomsAt ops env kind off fvs doms n : Result unit :=
  match n with 0 => ret tt | S j =>
    a <- unwrap Internal DomainIndex (nth_error fvs j) ;;
    b <- unwrap Internal DomainIndex (nth_error doms j) ;;
    ok <- opDefEq ops env (off+j) (fvarTypeD a) b ;;
    guard ok kind ParameterMismatch ;; checkDomsAt ops env kind off fvs doms j end.
Definition checkStructDomsAt ops env := checkDomsAt ops env Unsupported.
Definition checkBlockDomsAt ops env := checkDomsAt ops env Invalid.
Fixpoint checkBlockAgree ops env np cv0 s0 cvs : Result unit :=
  match cvs with [] => ret tt | (cv,s)::rest =>
    tq0 <- unwrap Internal FormerTelescope (openPisAtFvars np (cv_type cv0) 0) ;;
    tq <- unwrap Invalid ParameterMismatch (openPisAtFvars np (cv_type cv) 0) ;;
    guard (length (fst tq) =? length (fst tq0)) Invalid ParameterMismatch ;;
    checkBlockDomsAt ops env 0 (fst tq) (map fvarTypeD (fst tq0)) np ;;
    eq <- liftFueled UniverseMismatch (UniverseCompare.isEquiv s s0) ;;
    guard eq Invalid UniverseMismatch ;; checkBlockAgree ops env np cv0 s0 rest end.
Definition checkBlockInds ops env p isRec : Result (Env * (list ConstantVal * B.BlockShape)) :=
  match B.bs_members p with [] => fail Internal NoFormer | ms0::rest =>
    q <- checkBlockTele ops env (B.bs_nP p) ms0 ;;
    qs <- checkBlockTeles ops env (B.bs_nP p) rest ;;
    checkBlockAgree ops env (B.bs_nP p) (fst q) (snd q) qs ;;
    let p1 := B.withSort p (snd q) in let cvs := fst q :: map fst qs in
    ret (B.consBlockInds p1 isRec cvs 0 env,(cvs,p1)) end.
Fixpoint exprEq a b : bool :=
  match a,b with
  | EBVar i,EBVar j => i =? j | EFVar i ty,EFVar j ty' => (i =? j) && exprEq ty ty'
  | ESort u,ESort v => Level_eqb u v | EConst n us,EConst n' vs => Name_eqb n n' && B.levelListEq us vs
  | EApp a b,EApp a' b' | ELam a b,ELam a' b' | EForall a b,EForall a' b' => exprEq a a' && exprEq b b'
  | ELet a b c,ELet a' b' c' => exprEq a a' && exprEq b b' && exprEq c c'
  | ELit (LitNat i),ELit (LitNat j) => i =? j
  | ELit (LitStr a),ELit (LitStr b) => list_nat_eqb a b
  | EProj n i e,EProj n' j e' => Name_eqb n n' && (i =? j) && exprEq e e'
  | _,_ => false end.
Fixpoint exprListEq xs ys := match xs,ys with
  | [],[] => true | x::xs,y::ys => exprEq x y && exprListEq xs ys | _,_ => false end.
Definition structPsAt off np := map (fun k => EBVar (off+np-1-k)) (seq 0 np).
Definition structCtorResidOk t lps np off ni body :=
  exprEq (getAppFn body) (EConst t (map LParam lps)) &&
  (length (getAppArgs body) =? np+ni) && exprListEq (firstn np (getAppArgs body)) (structPsAt off np).
Fixpoint checkStructFieldSortsI ops env isProp (large : bool) s np fvs idxArgs n : Result (list Level) :=
  match n with 0 => ret [] | S j =>
    fv <- unwrap Internal FieldIndex (nth_error fvs j) ;;
    ty <- opInfer ops env (np+j) (fvarTypeD fv) ;;
    u <- opEnsureSort ops env (np+j) ty ;;
    (if negb isProp then
       ok <- liftFueled FieldUniverse (UniverseCompare.leq u s) ;; guard ok Invalid FieldUniverse
     else if large then guard (B.levelIsProp u || existsb (exprEq fv) idxArgs) Invalid LargePropElimination
     else ret tt) ;;
    us <- checkStructFieldSortsI ops env isProp large s np fvs idxArgs j ;; ret (us++[u]) end.
Definition checkSumCtor ops env0 env t lps np ni resSort isProp large cv nf cvTa : Result (ConstantVal * list Level) :=
  checkConstantVal ops env cv ;;
  cb <- unwrap Unsupported CtorTelescope (B.stripPis (np+nf) (cv_type cv)) ;;
  guard (structCtorResidOk t lps np nf ni (snd cb)) Invalid CtorReturn ;;
  cq <- unwrap Unsupported CtorTelescope (openPisAtFvars np (cv_type cv) 0) ;;
  tq <- unwrap Unsupported FormerTelescope (openPisAtFvars np (cv_type cvTa) 0) ;;
  checkStructDomsAt ops env 0 (fst cq) (map fvarTypeD (fst tq)) np ;;
  xq <- unwrap Unsupported CtorTelescope (openPisAtFvars nf (snd cq) np) ;;
  guard (exprEq (getAppFn (snd xq)) (EConst t (map LParam lps)) &&
    exprListEq (firstn np (getAppArgs (snd xq))) (fst cq) &&
    (length (getAppArgs (snd xq)) =? np+ni)) Unsupported CtorOpenReturn ;;
  guard (forallb (fun x => constsResolve env0 (fvarTypeD x)) (fst xq)) Unsupported FieldResolution ;;
  guard (forallb (constsResolve env0) (skipn np (getAppArgs (snd xq)))) Invalid IndexResolution ;;
  sorts <- checkStructFieldSortsI ops env isProp large resSort np (fst xq) (skipn np (getAppArgs (snd xq))) nf ;;
  ret (cv,sorts).
Fixpoint checkSumCtors ops env0 env t lps np ni resSort isProp large cvTa cs : Result (list (ConstantVal * nat) * list (list Level)) :=
  match cs with [] => ret ([],[]) | (cv,nf)::rest =>
    q <- checkSumCtor ops env0 env t lps np ni resSort isProp large cv nf cvTa ;;
    qs <- checkSumCtors ops env0 env t lps np ni resSort isProp large cvTa rest ;;
    ret ((fst q,nf)::fst qs,snd q::snd qs) end.
Fixpoint checkBlockCtors ops env0 env p members : Result (list (list (ConstantVal * nat)) * list (list (list Level))) :=
  match members with [] => ret ([],[]) | (ms,cvTa)::rest =>
    q <- checkSumCtors ops env0 env (cv_name (B.ms_cvT ms)) (B.blockLps p) (B.bs_nP p) (B.ms_nIdx ms)
      (B.bs_resSort p) (B.bs_isProp p) (B.bs_large p) cvTa (B.ms_ctors ms) ;;
    qs <- checkBlockCtors ops env0 env p rest ;; ret (fst q::fst qs,snd q::snd qs) end.
Fixpoint checkBlockIdxSorts ops env p members : Result (list (list Level)) :=
  match members with [] => ret [] | (ms,cvTa)::rest =>
    tq <- unwrap Internal FormerTelescope (openPisAtFvars (B.bs_nP p + B.ms_nIdx ms) (cv_type cvTa) 0) ;;
    sorts <- checkStructFieldSortsI ops env true false (B.bs_resSort p) (B.bs_nP p)
      (skipn (B.bs_nP p) (fst tq)) [] (B.ms_nIdx ms) ;;
    qs <- checkBlockIdxSorts ops env p rest ;; ret (sorts::qs) end.
Lemma bind_ok : forall A D (r : Result A) (f : A -> Result D) v,
  bind r f = ret v <-> exists x, r = ret x /\ f x = ret v.
Proof. intros A D [err|x] f v; simpl; split; intro h; try discriminate; eauto.
  destruct h as [y [h _]]; discriminate.
  destruct h as [y [h hy]]; inversion h; subst; exact hy.
Qed.
Lemma guard_ok : forall b kind site u,
  guard b kind site = ret u -> b = true /\ u = tt.
Proof. intros [|] kind site u h; simpl in h; inversion h; auto. Qed.
Lemma unwrap_ok : forall A kind site (o : option A) v,
  unwrap kind site o = ret v -> o = Some v.
Proof. intros A kind site [x|] v h; inversion h; reflexivity. Qed.

(** A successful constant check exposes the actual executable inference and
    sort-check runs, as well as every declaration-side scope guard. *)
Theorem checkConstantVal_inv : forall ops env cv,
  checkConstantVal ops env cv = ret tt ->
  Env_find env (cv_name cv) = None /\
  Name_mem (cv_name cv) reservedBasisNames = false /\
  Name_nodup (cv_lparams cv) = true /\
  looseBVarsBounded 0 (cv_type cv) = true /\ hasFvar (cv_type cv) = false /\
  allLevelParamsDefined (cv_lparams cv) (cv_type cv) = true /\
  constsResolve env (cv_type cv) = true /\
  exists st u, opInfer ops env 0 (cv_type cv) = ret st /\ opEnsureSort ops env 0 st = ret u.
Proof.
  intros ops env cv h; unfold checkConstantVal in h.
  apply bind_ok in h as [u1 [h1 h]]; apply bind_ok in h as [u2 [h2 h]].
  apply bind_ok in h as [u3 [h3 h]]; apply bind_ok in h as [u4 [h4 h]].
  apply bind_ok in h as [u5 [h5 h]]; apply bind_ok in h as [u6 [h6 h]].
  apply bind_ok in h as [u7 [h7 h]]; apply bind_ok in h as [st [hi h]].
  apply bind_ok in h as [u [hs h]].
  apply guard_ok in h1 as [h1 _]; apply guard_ok in h2 as [h2 _].
  apply guard_ok in h3 as [h3 _]; apply guard_ok in h4 as [h4 _].
  apply guard_ok in h5 as [h5 _]; apply guard_ok in h6 as [h6 _].
  apply guard_ok in h7 as [h7 _].
  apply negb_true_iff in h1,h2,h5.
  destruct (Env_find env (cv_name cv)); [discriminate|].
  repeat split; auto. exists st,u; auto.
Qed.
Lemma checkSumTele_shape : forall ops env cv n cv0 out s,
  checkSumTele ops env cv n cv0 = ret (out,s) ->
  out = cv0 \/ exists ty, out = mkConstantVal (cv_name cv) (cv_lparams cv) ty /\
    checkConstantVal ops env out = ret tt.
Proof.
  intros ops env cv n cv0 out s h; unfold checkSumTele in h.
  destruct (B.stripPis n (cv_type cv0)) as [[bs body]|] eqn:ht; [destruct body|].
  all: try (inversion h; left; reflexivity).
  all: apply bind_ok in h as [[ds u] [hw h]]; simpl in h;
    apply bind_ok in h as [[] [hc h]]; inversion h; subst;
    right; eexists; split; [reflexivity|exact hc].
Qed.
Theorem checkBlockTele_shape : forall ops env np ms out s,
  checkBlockTele ops env np ms = ret (out,s) ->
  cv_name out = cv_name (B.ms_cvT ms) /\ cv_lparams out = cv_lparams (B.ms_cvT ms) /\
  checkConstantVal ops env out = ret tt /\
  exists bs, B.stripPis (np+B.ms_nIdx ms) (cv_type out) = Some (bs,ESort s).
Proof.
  intros ops env np ms out s h; unfold checkBlockTele in h.
  apply bind_ok in h as [[] [hc h]]. apply bind_ok in h as [[cv u] [ht h]]; simpl in h.
  apply bind_ok in h as [[bs body] [hs h]]; simpl in h.
  destruct body; try discriminate. apply bind_ok in h as [[] [he h]].
  apply guard_ok in he as [he _]; apply Level_eqb_eq in he; subst.
  inversion h; subst. apply unwrap_ok in hs.
  apply checkSumTele_shape in ht as [he|[ty [he hc']]]; subst;
    repeat split; auto; exists bs; exact hs.
Qed.
Theorem checkBlockTeles_inv : forall ops env np members cvs,
  checkBlockTeles ops env np members = ret cvs ->
  length cvs = length members /\
  forall i ms, nth_error members i = Some ms ->
    exists q, nth_error cvs i = Some q /\ checkBlockTele ops env np ms = ret q.
Proof.
  intros ops env np members; induction members as [|ms members IH]; intros cvs h; simpl in h.
  - inversion h; subst; split; [reflexivity|intros [|i] m hm; discriminate].
  - apply bind_ok in h as [q [hq h]]; apply bind_ok in h as [qs [hqs h]].
    inversion h; subst cvs. destruct (IH qs hqs) as [hl hi]. split; [simpl; congruence|].
    intros [|i] m hm; simpl in *.
    + inversion hm; subst; exists q; auto.
    + exact (hi i m hm).
Qed.
Lemma checkSumCtor_stored : forall ops env0 env t lps np ni sort prop large cv nf cvTa out sorts,
  checkSumCtor ops env0 env t lps np ni sort prop large cv nf cvTa = ret (out,sorts) -> out = cv.
Proof.
  intros ops env0 env t lps np ni sort prop large cv nf cvTa out sorts h.
  unfold checkSumCtor in h.
  repeat match type of h with
  | bind ?a ?f = ret ?v => let x := fresh "x" in let hx := fresh "hx" in
      apply bind_ok in h as [x [hx h]]
  end.
  inversion h; reflexivity.
Qed.
Theorem checkSumCtors_stored : forall ops env0 env t lps np ni sort prop large cvTa cs out sorts,
  checkSumCtors ops env0 env t lps np ni sort prop large cvTa cs = ret (out,sorts) ->
  out = cs /\ length sorts = length cs.
Proof.
  intros ops env0 env t lps np ni sort prop large cvTa cs; induction cs as [|[cv nf] cs IH]; intros out sorts h; simpl in h.
  - inversion h; auto.
  - apply bind_ok in h as [[c us] [hc h]]; apply bind_ok in h as [[rest uss] [hr h]].
    inversion h; subst. apply checkSumCtor_stored in hc; subst c.
    destruct (IH rest uss hr); subst rest; simpl; split; congruence.
Qed.
End BlockInstallation.
Print Assumptions BlockInstallation.checkConstantVal_inv.
Example string_before_support_declines : forall ops,
  BlockInstallation.checkConstantVal ops Env_empty
    (mkConstantVal (NStr NAnon [120]) [] (ELit (LitStr [65]))) =
  BlockInstallation.fail BlockInstallation.Unsupported BlockInstallation.UnresolvedConstant.
Proof. reflexivity. Qed.
Example ordinary_unknown_constant_rejects : forall ops,
  BlockInstallation.checkConstantVal ops Env_empty
    (mkConstantVal (NStr NAnon [120]) [] (EConst (NStr NAnon [121]) [])) =
  BlockInstallation.fail BlockInstallation.Invalid BlockInstallation.UnresolvedConstant.
Proof. reflexivity. Qed.
Print Assumptions BlockInstallation.checkBlockTele_shape.
Print Assumptions BlockInstallation.checkSumCtors_stored.

