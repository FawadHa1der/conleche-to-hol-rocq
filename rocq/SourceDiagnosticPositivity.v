(** Complete rich nested-positivity traversal: actual state order,
    memoized container decisions, normalized field recording and exact
    source diagnostics, including field and container failure payloads. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall BlockPositivity SourceIndex
 CachedBlockPositivity SourceDiagnosticState SourceDiagnosticBlockOps SourceDiagnosticBlockFormers
 SourceDiagnosticBlockConstructors SourceDiagnosticBlockData SourceDiagnosticValues ScanTypes.
Import ListNotations BlockInstallation BlockPositivity SourceDiagnosticBlockOps SourceDiagnosticBlockFormers SourceDiagnosticBlockConstructors.
Unset Implicit Arguments.
Module SourceDiagnosticPositivity.
Module S:=SourceDiagnosticState.
Module O:=SourceDiagnosticBlockOps.
Module D:=SourceDiagnosticBlockData.
Module K:=CachedBlockPositivity.
Module B:=InductiveBlocks.
Definition text:=ScanTypes.bytes.
Local Open Scope diagnostic_block_scope.
Definition nestInstType ctx hi key:=S.lift(D.nestInstType ctx hi key).
Definition nestGroupCtors ctx np cs:=S.lift(D.nestGroupCtors ctx np cs).
Definition nestGrowGroup ctx hi us ds cs grp:=S.lift(D.nestGrowGroup ctx hi us ds cs grp).
Definition nestUniform ctx css:=S.lift(D.nestUniform ctx css).
Definition blockNestCtx p cvs find:=S.lift(D.blockNestCtx p cvs find).
Definition Walk := list NestHole -> nat -> nat -> Expr -> NestState -> S.CheckCM (NestFieldKind * (Expr * NestState)).
Fixpoint nestFields (rec : Walk) prog base n j cur st : S.CheckCM (list NestFieldKind * (list Expr * (Expr * NestState))) :=
  match n with 0 => ret ([],([], (cur,st))) | S n =>
    match cur with EForall a b =>
      q <- rec prog (base+j) 0 a st ;;
      qs <- nestFields rec prog base n (S j) (instantiate1 b (EFVar (base+j) a) 0) (snd (snd q)) ;;
      ret (fst q::fst qs,(fst (snd q)::fst (snd qs),snd (snd qs)))
    | _ => fail Invalid CtorTelescope(text("nested positivity: invalid nested inductive datatype, its constructor type does not bind its fields (official: ill-formed constructor)"%string)) end end.
Fixpoint nestCtors ctx ops env (rec : Expr -> Walk) prog hi us ds names holes cs st :
  S.CheckCM (list (list NestFieldKind * Expr) * NestState) :=
  match cs with [] => ret ([],st) | (cv,nf)::cs =>
    guard (Name_nodup (cv_lparams cv)) Invalid DuplicateLevels(text("nested positivity: invalid nested inductive datatype, its constructor has a duplicate universe level parameter (official: duplicate universe level parameter)"%string)) ;;
    crest <- unwrap Invalid ContainerParameters(text("nested positivity: invalid nested inductive datatype, its constructor type does not bind the parameters (official: ill-formed constructor)"%string)) (nestCrest names us ds holes (instantiateLevels (cv_lparams cv) us (cv_type cv))) ;;
    ty <- opInfer ops env hi crest ;; opEnsureSort ops env hi ty ;;
    q <- nestFields (rec crest) prog hi nf 0 crest st ;;
    let '(ks,(nds,(cur,st))) := q in
    guard (negb (existsb (fun i => negb (kindOrdinary (nth i ks Ordinary)) &&
      structUsedLater (closeTelescope nds hi cur) 0 i) (seq 0 nf))) Invalid DependentRecursiveField(text("nested positivity: non valid occurrence of the datatypes being declared (a later field or the result depends on a recursive or nested field)"%string)) ;;
    guard (nestResHead cur && forallb (fun x => negb (nestOcc (ctxNames ctx) (ctxNumParams ctx) hi x)) (getAppArgs cur)) Invalid CtorReturn(text("nested positivity: invalid return type "%string)++[8212]++text(" a constructor's result index mentions the block"%string)) ;;
    let st := mkNestState (stateKeys st) (stateActive st) (stateCtorNfs st ++ [nestCtorNf ctx prog hi us ds cv nds cur]) in
    qs <- nestCtors ctx ops env rec prog hi us ds names holes cs st ;;
    ret ((ks,closeTelescope nds hi cur)::fst qs,snd qs) end.
Definition nestFrame ctx ops env (rec : Walk) prog hi us ds np grp st : S.CheckCM NestState :=
  opInfer ops env hi (mkAppN (EConst (fst (hd (NAnon,ESort LZero) grp)) us) ds) ;;
  let prog' := rev (map (fun p => mkNestHole (mkNestKey (fst p) us ds) hi) grp) ++ prog in
  cs <- nestGroupCtors ctx np (map fst grp) ;;
  q <- nestCtors ctx ops env (fun _ => rec) prog' (hi+List.length grp) us ds (map fst grp)
    (mapIdx (fun i p => EFVar (hi+i) (snd p)) grp) cs st ;; ret (snd q).
Definition nestContNew ctx ops env rec prog kb n us ds np cty st : S.CheckCM (NestFieldKind * NestState) :=
  let wp := nestWalkStack ctx prog ds in
  grp <- nestGrowGroup ctx (hiAt ctx (List.length wp)) us ds (nestFrameMates ctx n) [(n,cty)] ;;
  let act := stateActive st in
  let st := mkNestState (stateKeys st) (map (fun p => mkNestKey (fst p) us ds) grp ++ act) (stateCtorNfs st) in
  st <- nestFrame ctx ops env rec wp (hiAt ctx (List.length wp)) us ds np grp st ;;
  ret (Nested (negb (kb =? 0)),mkNestState
    (if rootParams ctx ds then nestAcceptGroup us ds grp (stateKeys st) else stateKeys st)
    act (stateCtorNfs st)).
Definition nestContKey ctx ops env rec prog kb n us ds np cty st : S.CheckCM (NestFieldKind * NestState) :=
  if existsb (keyEq (mkNestKey n us ds)) (stateActive st) then fail Invalid ActiveContainer(text("nested positivity: non valid occurrence of the datatypes being declared (an instantiation in progress, reached through reduction)"%string))
  else if rootParams ctx ds && existsb (keyEq (mkNestKey n us ds)) (stateKeys st) then ret (Nested (negb (kb =? 0)),st)
  else nestContNew ctx ops env rec prog kb n us ds np cty st.
Definition nestCont ctx ops env rec prog kb n us args st : S.CheckCM (NestFieldKind * NestState) :=
  q <- unwrap Invalid NonValidOccurrence(text("nested positivity: non valid occurrence of the datatypes being declared"%string)) (nestContainer ctx n) ;;
  guard (negb ((List.length args <? fst q) || negb (forallb
    (fun x => negb (nestOcc (ctxNames ctx) (ctxNumParams ctx) (hiAt ctx (List.length prog)) x)) (skipn (fst q) args)))) Invalid NonValidOccurrence(text("nested positivity: non valid occurrence of the datatypes being declared"%string)) ;;
  guard (negb (Name_eqb n quotName)) Invalid NonValidOccurrence(text("nested positivity: non valid occurrence of the datatypes being declared"%string)) ;;
  guard (forallb (fun x => (bvarBound x =? 0) && (fvarRange x <=? hiAt ctx (List.length prog))) (firstn (fst q) args)) Invalid ContainerLocalVariable(text("nested positivity: nested inductive datatypes parameters cannot contain local variables"%string)) ;;
  ni <- nestInstType ctx (hiAt ctx (List.length prog)) (mkNestKey n us (firstn (fst q) args)) ;;
  guard (List.length args =? fst q + fst ni) Invalid ContainerArity(text("nested positivity: type expected (a container instance that is not fully applied)"%string)) ;;
  nestContKey ctx ops env rec prog kb n us (firstn (fst q) args) (fst q) (snd ni) st.
Fixpoint nestPos ops env ctx fuel : Walk :=
  match fuel with 0 => fun _ _ _ _ _ => fail Unsupported PositivityFuel(text("nested positivity: fuel"%string))
  | S fuel => fun prog dep kb e st =>
    let hi := hiAt ctx (List.length prog) in
    w <- opWhnf ops env dep e ;;
    if negb (nestOcc (ctxNames ctx) (ctxNumParams ctx) hi w) then
      ret (Ordinary,((if nestOcc (ctxNames ctx) (ctxNumParams ctx) hi e then w else e),st))
    else match w with
    | EForall a b =>
      guard (negb (nestOcc (ctxNames ctx) (ctxNumParams ctx) hi a)) Invalid NegativeOccurrence(text("nested positivity: non positive occurrence of the datatypes being declared"%string)) ;;
      q <- nestPos ops env ctx fuel prog (S dep) (S kb) (instantiate1 b (EFVar dep a) 0) st ;;
      ret (fst q,(EForall a (abstract1 (fst (snd q)) dep 0),snd (snd q)))
    | _ => let args := getAppArgs w in
      match getAppFn w with
      | EFVar i _ =>
        h <- unwrap Invalid NonValidOccurrence(text("nested positivity: non valid occurrence of the datatypes being declared"%string)) (nestHoleAt ctx prog i) ;;
        guard (forallb (fun x => negb (nestOcc (ctxNames ctx) (ctxNumParams ctx) hi x)) args &&
          (List.length args + List.length (keyArgs (holeKey h)) =? nestArity ctx (keyName (holeKey h)))) Invalid NonValidOccurrence(text("nested positivity: non valid occurrence of the datatypes being declared"%string)) ;;
        ret ((if i <? hiAt ctx 0 then (if kb =? 0 then Recursive (i-ctxNumParams ctx) else Reflexive (i-ctxNumParams ctx)) else InProgress),(w,st))
      | EConst n us =>
        guard (negb (Name_mem n (ctxNames ctx))) Invalid NonValidOccurrence(text("nested positivity: non valid occurrence of the datatypes being declared"%string)) ;;
        q <- nestCont ctx ops env (nestPos ops env ctx fuel) prog kb n us args st ;; ret (fst q,(w,snd q))
      | _ => fail Invalid NonValidOccurrence(text("nested positivity: non valid occurrence of the datatypes being declared"%string)) end end end.
Fixpoint nestRoot ops env ctx holes css st : S.CheckCM (list (list (list NestFieldKind * Expr)) * NestState) :=
  match css with [] => ret ([],st) | cs::css =>
    q <- nestCtors ctx ops env (fun crest => nestPos ops env ctx (whnfWalkFuel crest)) [] (hiAt ctx 0)
      (map LParam (ctxLps ctx)) (ctxParams ctx) (ctxNames ctx) holes cs st ;;
    qs <- nestRoot ops env ctx holes css (snd q) ;; ret (fst q::fst qs,snd qs) end.
Fixpoint nestSeeds ops env ctx seeds st : S.CheckCM NestState :=
  match seeds with [] => ret st | (key,np)::ks =>
    let fuel := fold_left (fun a d => Nat.max a (whnfWalkFuel d)) (keyArgs key) fuelSlack in
    q <- nestInstType ctx (hiAt ctx 0) key ;;
    r <- nestContKey ctx ops env (nestPos ops env ctx fuel) [] 0 (keyName key) (keyLevels key) (keyArgs key) np (snd q) st ;;
    nestSeeds ops env ctx ks (snd r) end.
Definition nestedBlockPositivity ops env ctx css : S.CheckCM NestedPositivity :=
  holes <- unwrap Internal MissingHole(text("nested positivity: a member is not a stored former"%string)) (nestHoles ctx) ;;
  nestUniform ctx css ;;
  q <- nestRoot ops env ctx holes css emptyState ;;
  ret (mkNestedPositivity (stateKeys (snd q)) (map (map fst) (fst q))
    (map (map snd) (fst q)) (stateCtorNfs (snd q))).
Fixpoint checkAbsCtorSorts ops env ctx (cs : list (ConstantVal * nat)) (os : list (list NestFieldKind * Expr)) : S.CheckCM unit :=
  match cs,os with c::cs,o::os =>
    guard (allLevelParamsDefined (ctxLps ctx) (snd o)) Internal UndeclaredLevel(text("direct rec: a positivity normal form outside the block's level parameters"%string)) ;;
    xq <- unwrap Internal CtorTelescope(text("direct rec: abstracted constructor fields"%string)) (openPisAtFvars (snd c) (snd o) (hiAt ctx 0)) ;;
    checkStructFieldSortsI ops env (B.levelIsProp (ctxSort ctx)) false (ctxSort ctx) (hiAt ctx 0) (fst xq) [] (snd c) ;;
    checkAbsCtorSorts ops env ctx cs os
  | _,_ => ret tt end.
Fixpoint checkAbsCtorSortsAll ops env ctx css oss : S.CheckCM unit :=
  match css,oss with cs::css,os::oss => checkAbsCtorSorts ops env ctx cs os ;; checkAbsCtorSortsAll ops env ctx css oss
  | _,_ => ret tt end.
Definition checkBlockPositivity ops env find p cvs css : S.CheckCM (list (list (list NestFieldKind)) * (list (list Expr) * NestState)) :=
  q <- blockNestCtx p cvs find ;;
  let '(ctx,holes) := q in
  nestUniform ctx css ;;
  r <- nestRoot ops env ctx holes css emptyState ;;
  checkAbsCtorSortsAll ops env ctx css (fst r) ;;
  ret (map (map fst) (fst r),(map (map snd) (fst r),snd r)).

Lemma inst_refines ctx hi key:S.Refines(nestInstType ctx hi key)(K.nestInstType ctx hi key).
Proof. apply SourceDiagnosticValues.lift_same,D.instType_erasure. Qed.
Lemma group_refines ctx np cs:S.Refines(nestGroupCtors ctx np cs)(K.nestGroupCtors ctx np cs).
Proof. apply SourceDiagnosticValues.lift_same,D.groupCtors_erasure. Qed.
Lemma grow_refines ctx hi us ds cs grp:S.Refines(nestGrowGroup ctx hi us ds cs grp)(K.nestGrowGroup ctx hi us ds cs grp).
Proof. apply SourceDiagnosticValues.lift_same,D.growGroup_erasure. Qed.
Lemma uniform_refines ctx css:S.Refines(nestUniform ctx css)(K.nestUniform ctx css).
Proof. apply SourceDiagnosticValues.lift_same,D.uniform_erasure. Qed.
Lemma context_refines p cvs find:S.Refines(blockNestCtx p cvs find)(K.blockNestCtx p cvs find).
Proof. apply SourceDiagnosticValues.lift_same,D.context_erasure. Qed.
Definition Walks(r:Walk)(q:K.Walk):Prop:=forall prog dep kb e st,S.Refines(r prog dep kb e st)(q prog dep kb e st).
Ltac step:=apply S.bind_refines;[|intro].
Theorem fields:forall r q,Walks r q->forall prog base n j cur st,
 S.Refines(nestFields r prog base n j cur st)(K.nestFields q prog base n j cur st).
Proof.
 intros r q Same prog base n;induction n;intros j cur st;cbn[nestFields K.nestFields];[apply O.ret_refines|].
 destruct cur;try apply O.fail_refines;step;[apply Same|];step;[apply IHn|apply O.ret_refines].
Qed.
Section Correspondence.
Variables(r:O.Ops)(q:CachedBlockOps.CachedBlockOps.Ops).
Hypothesis Same:O.Related r q.
Theorem ctors:forall ctx env a b,(forall e,Walks(a e)(b e))->forall prog hi us ds names holes cs st,
 S.Refines(nestCtors ctx r env a prog hi us ds names holes cs st)(K.nestCtors ctx q env b prog hi us ds names holes cs st).
Proof.
 intros ctx env a b Rec prog hi us ds names holes cs;induction cs as[|[cv nf]cs IH];intro st;cbn[nestCtors K.nestCtors];[apply O.ret_refines|].
 step;[apply O.guard_refines|];step;[apply O.unwrap_refines|];step;[apply(O.related_infer r q Same)|];step;[apply(O.related_sort r q Same)|].
 apply S.bind_refines;[apply fields,Rec|intros[ks[nds[cur st']]]].
 step;[apply O.guard_refines|];step;[apply O.guard_refines|];step;[apply IH|apply O.ret_refines].
Qed.
Theorem frame:forall ctx env a b,Walks a b->forall prog hi us ds np grp st,
 S.Refines(nestFrame ctx r env a prog hi us ds np grp st)(K.nestFrame ctx q env b prog hi us ds np grp st).
Proof.
 intros;unfold nestFrame,K.nestFrame;step;[apply(O.related_infer r q Same)|];step;[apply group_refines|];step;[apply ctors;intro;assumption|apply O.ret_refines].
Qed.
Theorem new:forall ctx env a b,Walks a b->forall prog kb n us ds np cty st,
 S.Refines(nestContNew ctx r env a prog kb n us ds np cty st)(K.nestContNew ctx q env b prog kb n us ds np cty st).
Proof. intros;unfold nestContNew,K.nestContNew;step;[apply grow_refines|];step;[apply frame;assumption|apply O.ret_refines]. Qed.
Theorem key:forall ctx env a b,Walks a b->forall prog kb n us ds np cty st,
 S.Refines(nestContKey ctx r env a prog kb n us ds np cty st)(K.nestContKey ctx q env b prog kb n us ds np cty st).
Proof.
 intros;unfold nestContKey,K.nestContKey.
 destruct(existsb _ _);[apply O.fail_refines|];destruct(andb _ _);[apply O.ret_refines|apply new;assumption].
Qed.
Theorem cont:forall ctx env a b,Walks a b->forall prog kb n us args st,
 S.Refines(nestCont ctx r env a prog kb n us args st)(K.nestCont ctx q env b prog kb n us args st).
Proof.
 intros;unfold nestCont,K.nestCont;step;[apply O.unwrap_refines|];step;[apply O.guard_refines|];step;[apply O.guard_refines|];step;[apply O.guard_refines|].
 step;[apply inst_refines|];step;[apply O.guard_refines|apply key;assumption].
Qed.
Theorem pos:forall env ctx fuel,Walks(nestPos r env ctx fuel)(K.nestPos q env ctx fuel).
Proof.
 intros env ctx fuel;induction fuel as[|fuel IH];intros prog dep kb e st;cbn[nestPos K.nestPos];[apply O.fail_refines|].
 step;[apply(O.related_whnf r q Same)|];destruct(negb _);[apply O.ret_refines|].
 destruct a;cbn[getAppFn];try apply O.fail_refines.
 - step;[apply O.unwrap_refines|];step;[apply O.guard_refines|apply O.ret_refines].
 - step;[apply O.guard_refines|];step;[apply cont;exact IH|apply O.ret_refines].
 - destruct(getAppFn a1);try apply O.fail_refines.
   + step;[apply O.unwrap_refines|];step;[apply O.guard_refines|apply O.ret_refines].
   + step;[apply O.guard_refines|];step;[apply cont;exact IH|apply O.ret_refines].
 - step;[apply O.guard_refines|];step;[apply IH|apply O.ret_refines].
Qed.
Theorem root:forall env ctx holes css st,
 S.Refines(nestRoot r env ctx holes css st)(K.nestRoot q env ctx holes css st).
Proof.
 intros env ctx holes css;induction css as[|cs css IH];intro st;cbn[nestRoot K.nestRoot];[apply O.ret_refines|].
 step;[apply ctors;intro;apply pos|];step;[apply IH|apply O.ret_refines].
Qed.
Theorem seeds:forall env ctx seeds st,
 S.Refines(nestSeeds r env ctx seeds st)(K.nestSeeds q env ctx seeds st).
Proof.
 intros env ctx seeds;induction seeds as[|[key' np]seeds IH];intro st;cbn[nestSeeds K.nestSeeds];[apply O.ret_refines|].
 step;[apply inst_refines|];step;[apply key,pos|apply IH].
Qed.
Theorem abstract_sorts:forall env ctx cs os,
 S.Refines(checkAbsCtorSorts r env ctx cs os)(K.checkAbsCtorSorts q env ctx cs os).
Proof.
 intros env ctx cs;induction cs as[|[cv nf]cs IH];intros[|[ks e]os];cbn[checkAbsCtorSorts K.checkAbsCtorSorts];try apply O.ret_refines.
 step;[apply O.guard_refines|];step;[apply O.unwrap_refines|];step;[apply SourceDiagnosticBlockConstructors.fieldSorts_refine;exact Same|apply IH].
Qed.
Theorem all_sorts:forall env ctx css oss,
 S.Refines(checkAbsCtorSortsAll r env ctx css oss)(K.checkAbsCtorSortsAll q env ctx css oss).
Proof.
 intros env ctx css;induction css as[|cs css IH];intros[|os oss];cbn[checkAbsCtorSortsAll K.checkAbsCtorSortsAll];try apply O.ret_refines.
 step;[apply abstract_sorts|apply IH].
Qed.
Theorem nested:forall env ctx css,
 S.Refines(nestedBlockPositivity r env ctx css)(K.nestedBlockPositivity q env ctx css).
Proof.
 intros;unfold nestedBlockPositivity,K.nestedBlockPositivity;step;[apply O.unwrap_refines|];step;[apply uniform_refines|];step;[apply root|apply O.ret_refines].
Qed.
Theorem block:forall env find p cvs css,
 S.Refines(checkBlockPositivity r env find p cvs css)(K.checkBlockPositivity q env find p cvs css).
Proof.
 intros;unfold checkBlockPositivity,K.checkBlockPositivity.
 apply S.bind_refines;[apply context_refines|intros[ctx holes]].
 step;[apply uniform_refines|];step;[apply root|];step;[apply all_sorts|apply O.ret_refines].
Qed.
End Correspondence.
End SourceDiagnosticPositivity.
Print Assumptions SourceDiagnosticPositivity.pos.
Print Assumptions SourceDiagnosticPositivity.block.
