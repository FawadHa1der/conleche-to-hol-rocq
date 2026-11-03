(** The uniform inductive installation pass and tail, including source
    projection bodies and guards. This is the complete pure executable
    [checkBlock] route over source CheckerOps. Connecting its accepted runs
    to the set model and the concrete frontend checker remains separate. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax BlockParts BlockInstall BlockPositivity BlockRecursor BlockRecCheck.
Import ListNotations.
Unset Implicit Arguments.
Module UniformBlockInstall.
Import BlockInstallation BlockPositivity BlockRecursors GeneratedRecursorCheck.
Module B := InductiveBlocks.
Fixpoint liftLoose amount cutoff e :=
  match e with
  | EBVar i => if cutoff <=? i then EBVar (i+amount) else EBVar i
  | EApp a b => EApp (liftLoose amount cutoff a) (liftLoose amount cutoff b)
  | ELam a b => ELam (liftLoose amount cutoff a) (liftLoose amount (S cutoff) b)
  | EForall a b => EForall (liftLoose amount cutoff a) (liftLoose amount (S cutoff) b)
  | ELet a b c => ELet (liftLoose amount cutoff a) (liftLoose amount cutoff b) (liftLoose amount (S cutoff) c)
  | EProj s i e => EProj s i (liftLoose amount cutoff e) | _ => e end.
Fixpoint instantiate1Lift e v d :=
  match e with
  | EBVar i => if i =? d then liftLoose d 0 v else if d <? i then EBVar (i-1) else EBVar i
  | EApp a b => EApp (instantiate1Lift a v d) (instantiate1Lift b v d)
  | ELam a b => ELam (instantiate1Lift a v d) (instantiate1Lift b v (S d))
  | EForall a b => EForall (instantiate1Lift a v d) (instantiate1Lift b v (S d))
  | ELet a b c => ELet (instantiate1Lift a v d) (instantiate1Lift b v d) (instantiate1Lift c v (S d))
  | EProj s i e => EProj s i (instantiate1Lift e v d) | _ => e end.
Fixpoint instPisAtLift args e := match args,e with
  | [],_ => Some e | a::args,EForall _ body => instPisAtLift args (instantiate1Lift body a 0) | _,_ => None end.
Definition structProjPs np := map (fun k => EBVar (np-k)) (seq 0 np).
Definition structProjArgP t i := EProj t i (EBVar 0).
Fixpoint structProjBodiesGo t n i e : option (list Expr) := match n,e with
  | 0,_ => Some [] | S n,EForall dom body =>
    option_map (cons dom) (structProjBodiesGo t n (S i) (instantiate1Lift body (structProjArgP t i) 0))
  | _,_ => None end.
Definition structProjBodies t np nf cty := optionBind (instPisAtLift (structProjPs np) cty) (structProjBodiesGo t nf 0).
Definition structProjGuards cty np nf sorts := map (fun i => fold_left
  (fun acc j => if structUsedLater cty np j then LMax acc (nth j sorts LZero) else acc)
  (seq 0 i) (nth i sorts LZero)) (seq 0 nf).
Definition checkStructProjTable t c lps np nf sort guards cv env : Result Env :=
  bodies <- unwrap Internal CtorTelescope (structProjBodies t np nf (cv_type cv)) ;;
  guard ((length bodies =? nf) && forallb (fun b => negb (hasFvar b) &&
    allLevelParamsDefined lps b && constsResolve env b && looseBVarsBounded (np+1) b) bodies) Internal LooseVariable ;;
  guard (isSome (Env_find env t)) Internal MissingContainer ;;
  guard (negb (isSome (Env_findTable env t))) Invalid DuplicateName ;;
  ret (mkEnv (env_consts env) (mkProjTable t lps np c nf sort bodies guards::env_tables env)).
Record BlockPass := mkBlockPass {
  passEnv : Env; passFormers : list ConstantVal; passShape : B.BlockShape;
  passCtors : list (list (ConstantVal*nat)); passSorts : list (list (list Level));
  passKinds : list (list (list NestFieldKind)); passNormals : list (list Expr);
  passParams : list Expr; passReading : ClassRead; passClasses : list TargetMajor;
  passTable : list NestCtorNf
}.
Definition checkBlockPass ops env p isRec : Result BlockPass :=
  ind <- checkBlockInds ops env p isRec ;;
  let '(env1,(cvs,p1)) := ind in
  cs <- checkBlockCtors ops env1 env1 p1 (combine (B.bs_members p1) cvs) ;;
  q <- blockNestCtx p1 cvs (Env_find env1) ;;
  let '(ctx,holes) := q in
  cls <- checkBlockClasses ops env1 p1 (ctxParams ctx) (fst cs) ;;
  pos <- checkBlockPositivity ops env1 (Env_find env1) p1 cvs (fst cs) ;;
  let '(kinds,(nfs,st)) := pos in
  st <- nestSeeds ops env1 ctx (classSeeds ctx holes (snd cls)) st ;;
  ret (mkBlockPass env1 cvs p1 (fst cs) (snd cs) kinds nfs (ctxParams ctx)
    (fst cls) (snd cls) (stateCtorNfs st)).
Fixpoint checkBlockTables p (entries : list (B.MemberShape*(list (ConstantVal*nat)*list (list Level)))) env : Result Env :=
  match entries with [] => ret env | (ms,(ctors,sortss))::rest =>
    env' <- (match ctors,sortss with [(cv,nf)],[sorts] =>
      if B.ms_nIdx ms =? 0 then
        checkStructProjTable (cv_name (B.ms_cvT ms)) (cv_name cv) (B.blockLps p) (B.bs_nP p) nf (B.bs_resSort p)
          (structProjGuards (cv_type cv) (B.bs_nP p) nf sorts) cv env
      else ret env
    | _,_ => ret env end) ;;
    checkBlockTables p rest env' end.
Definition checkBlockTail ops block q : Result Env :=
  let p := passShape q in
  checkBlockIdxSorts ops (passEnv q) p (combine (B.bs_members p) (passFormers q)) ;;
  let env2 := B.consBlockCtors (B.bs_nP p) (passCtors q) (passEnv q) in
  out <- genRecCheck ops env2 p (blockNestedBit p (passKinds q)) (passParams q)
    (passTable q) (passReading q) (passClasses q) (passFormers q) block ;;
  let env3 := consBlockRecsT (Env_find env2) p 0 out env2 in
  checkBlockTables p (combine (B.bs_members p) (combine (passCtors q) (passSorts q))) env3.
Definition checkBlock ops env block p : Result Env :=
  guard (Name_nodup (map (fun c => cv_name (fst c)) (B.allCtors p)) && Name_nodup (B.memberNames p)) Invalid DuplicateName ;;
  q <- checkBlockPass ops env p (B.blockRawRec p) ;;
  checkBlockTail ops block q.
Definition checkInductive ops env block np : Result Env :=
  p <- unwrap Unsupported FormerTelescope (B.blockParts np block) ;;
  checkBlock ops env block (B.toBlockShape p).

(** Successful executable checking supplies its run witnesses. None of the
    witnesses below asks the caller to supply a resulting semantic model. *)
Theorem checkBlock_run : forall ops env block p out,
  checkBlock ops env block p = ret out ->
  Name_nodup (map (fun c => cv_name (fst c)) (B.allCtors p)) = true /\
  Name_nodup (B.memberNames p) = true /\
  exists q, checkBlockPass ops env p (B.blockRawRec p) = ret q /\ checkBlockTail ops block q = ret out.
Proof.
  intros ops env block p out h; unfold checkBlock in h.
  apply bind_ok in h as [[] [hg h]]; apply guard_ok in hg as [hg _].
  apply andb_true_iff in hg as [hc hm]. apply bind_ok in h as [q [hp ht]].
  split; [exact hc|split; [exact hm|exists q; auto]].
Qed.
Theorem checkInductive_run : forall ops env block np out,
  checkInductive ops env block np = ret out ->
  exists p, B.blockParts np block = Some p /\ checkBlock ops env block (B.toBlockShape p) = ret out.
Proof. intros ops env block np out h; apply bind_ok in h as [p [hp h]]; apply unwrap_ok in hp; eauto. Qed.
Theorem checkBlockTail_run : forall ops block q out,
  checkBlockTail ops block q = ret out ->
  exists isorts recs,
    checkBlockIdxSorts ops (passEnv q) (passShape q) (combine (B.bs_members (passShape q)) (passFormers q)) = ret isorts /\
    let env2 := B.consBlockCtors (B.bs_nP (passShape q)) (passCtors q) (passEnv q) in
    genRecCheck ops env2 (passShape q) (blockNestedBit (passShape q) (passKinds q)) (passParams q)
      (passTable q) (passReading q) (passClasses q) (passFormers q) block = ret recs /\
    checkBlockTables (passShape q)
      (combine (B.bs_members (passShape q)) (combine (passCtors q) (passSorts q)))
      (consBlockRecsT (Env_find env2) (passShape q) 0 recs env2) = ret out.
Proof.
  intros ops block q out h; unfold checkBlockTail in h.
  apply bind_ok in h as [isorts [hi h]]; apply bind_ok in h as [recs [hr ht]].
  exists isorts,recs; auto.
Qed.
Lemma checkStructProjTable_constants : forall t c lps np nf sort guards cv env out,
  checkStructProjTable t c lps np nf sort guards cv env = ret out -> env_consts out = env_consts env.
Proof.
  intros t c lps np nf sort guards cv env out h; unfold checkStructProjTable in h.
  apply bind_ok in h as [bodies [hb h]].
  apply bind_ok in h as [[] [h1 h]]. apply bind_ok in h as [[] [h2 h]].
  apply bind_ok in h as [[] [h3 h]]. inversion h; reflexivity.
Qed.
Theorem checkBlockTables_constants : forall p entries env out,
  checkBlockTables p entries env = ret out -> env_consts out = env_consts env.
Proof.
  intros p entries; induction entries as [|[ms [ctors sortss]] entries IH]; intros env out h; simpl in h.
  - inversion h; reflexivity.
  - apply bind_ok in h as [env' [ht h]]. rewrite (IH env' out h).
    destruct ctors as [|[cv nf] [|c rest]]; try (inversion ht; reflexivity).
    destruct sortss as [|sorts [|s rest]]; try (inversion ht; reflexivity).
    destruct (B.ms_nIdx ms =? 0); [eapply checkStructProjTable_constants; eauto|inversion ht; reflexivity].
Qed.
End UniformBlockInstall.
Print Assumptions UniformBlockInstall.checkBlock_run.
Print Assumptions UniformBlockInstall.checkBlockTail_run.
