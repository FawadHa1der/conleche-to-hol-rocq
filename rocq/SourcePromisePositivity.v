(** The full nested positivity walk with actual deferred queries.
    All recorded normalized fields, active/memoized groups, seed ordering,
    diagnostic messages and cache states follow the source traversal. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat.
From ConLeche Require Import Syntax LevelCompare BlockParts BlockInstall BlockPositivity SourceIndex
 SourceDiagnosticResult SourceDiagnosticState SourceDiagnosticBlockOps SourceDiagnosticBlockData SourceDiagnosticPositivity
 SourcePromiseState SourcePromiseBlockOps SourcePromiseBlockFormers SourcePromiseBlockConstructors
 SourcePromiseBlockContext SourcePromiseContainerQueries SourcePromiseBlockData SourcePromiseResult
 SourcePromiseMappedState SourcePromiseMappedBind SourcePromiseQueryProgram SourcePromiseReadBind SourcePromiseQueryGuard ScanTypes.
Import ListNotations BlockInstallation BlockPositivity SourcePromiseBlockOps SourcePromiseBlockFormers SourcePromiseBlockConstructors.
Unset Implicit Arguments.
Module SourcePromisePositivity.
Module S:=SourcePromiseState.
Module O:=SourcePromiseBlockOps.
Module D:=SourceDiagnosticPositivity.
Module SD:=SourceDiagnosticState.
Module C:=SourcePromiseBlockContext.
Module N:=SourcePromiseContainerQueries.
Module BD:=SourcePromiseBlockData.
Module Q:=SourcePromiseQueryProgram.
Module B:=InductiveBlocks.
Definition text:=ScanTypes.bytes.
Local Open Scope promise_block_scope.
Definition nestInstType ctx hi key:=S.query(BD.nestInstType ctx hi key).
Definition nestGroupCtors(ctx:C.Context)np cs:=S.query(BD.nestGroupCtors np cs).
Definition nestGrowGroup ctx hi us ds cs grp:=S.query(BD.nestGrowGroup ctx hi us ds cs grp).
Definition nestUniform ctx css:=S.lift(C.nestUniform ctx css).
Definition blockNestCtx p cvs:=S.query(BD.blockNestCtx p cvs).
Definition arityTest ctx(prog:list NestHole)args h:Q.Program bool:=
 if forallb(fun x=>negb(nestOcc(C.ctxNames ctx)(C.ctxNumParams ctx)(C.hiAt ctx(List.length prog))x))args
 then Q.bind nat bool(N.arity(keyName(holeKey h)))(fun arity=>Q.ret bool(List.length args+List.length(keyArgs(holeKey h))=?arity))
 else Q.ret bool false.
Definition arityGuard ctx prog args h:=SourcePromiseQueryGuard.guard(arityTest ctx prog args h)
 Invalid NonValidOccurrence(text("nested positivity: non valid occurrence of the datatypes being declared"%string)).
Definition Walk := list NestHole -> nat -> nat -> Expr -> NestState -> S.CheckCM (NestFieldKind * (Expr * NestState)).
Fixpoint nestFields (rec : Walk) prog base n j cur st : S.CheckCM (list NestFieldKind * (list Expr * (Expr * NestState))) :=
  match n with 0 => ret ([],([], (cur,st))) | S n =>
    match cur with EForall a b =>
      q <- rec prog (base+j) 0 a st ;;
      qs <- nestFields rec prog base n (S j) (instantiate1 b (EFVar (base+j) a) 0) (snd (snd q)) ;;
      ret (fst q::fst qs,(fst (snd q)::fst (snd qs),snd (snd qs)))
    | _ => fail Invalid CtorTelescope(text("nested positivity: invalid nested inductive datatype, its constructor type does not bind its fields (official: ill-formed constructor)"%string)) end end.
Fixpoint nestCtors ctx ops (rec : Expr -> Walk) prog hi us ds names holes cs st :
  S.CheckCM (list (list NestFieldKind * Expr) * NestState) :=
  match cs with [] => ret ([],st) | (cv,nf)::cs =>
    guard (Name_nodup (cv_lparams cv)) Invalid DuplicateLevels(text("nested positivity: invalid nested inductive datatype, its constructor has a duplicate universe level parameter (official: duplicate universe level parameter)"%string)) ;;
    crest <- unwrap Invalid ContainerParameters(text("nested positivity: invalid nested inductive datatype, its constructor type does not bind the parameters (official: ill-formed constructor)"%string)) (nestCrest names us ds holes (instantiateLevels (cv_lparams cv) us (cv_type cv))) ;;
    ty <- opInfer ops hi crest ;; opEnsureSort ops hi ty ;;
    q <- nestFields (rec crest) prog hi nf 0 crest st ;;
    let '(ks,(nds,(cur,st))) := q in
    guard (negb (existsb (fun i => negb (kindOrdinary (nth i ks Ordinary)) &&
      structUsedLater (closeTelescope nds hi cur) 0 i) (seq 0 nf))) Invalid DependentRecursiveField(text("nested positivity: non valid occurrence of the datatypes being declared (a later field or the result depends on a recursive or nested field)"%string)) ;;
    guard (nestResHead cur && forallb (fun x => negb (nestOcc (C.ctxNames ctx) (C.ctxNumParams ctx) hi x)) (getAppArgs cur)) Invalid CtorReturn(text("nested positivity: invalid return type "%string)++[8212]++text(" a constructor's result index mentions the block"%string)) ;;
    let st := mkNestState (stateKeys st) (stateActive st) (stateCtorNfs st ++ [C.nestCtorNf ctx prog hi us ds cv nds cur]) in
    qs <- nestCtors ctx ops rec prog hi us ds names holes cs st ;;
    ret ((ks,closeTelescope nds hi cur)::fst qs,snd qs) end.
Definition nestFrame ctx ops (rec : Walk) prog hi us ds np grp st : S.CheckCM NestState :=
  opInfer ops hi (mkAppN (EConst (fst (hd (NAnon,ESort LZero) grp)) us) ds) ;;
  let prog' := rev (map (fun p => mkNestHole (mkNestKey (fst p) us ds) hi) grp) ++ prog in
  cs <- nestGroupCtors ctx np (map fst grp) ;;
  q <- nestCtors ctx ops (fun _ => rec) prog' (hi+List.length grp) us ds (map fst grp)
    (mapIdx (fun i p => EFVar (hi+i) (snd p)) grp) cs st ;; ret (snd q).
Definition nestContNew ctx ops rec prog kb n us ds np cty st : S.CheckCM (NestFieldKind * NestState) :=
  let wp := C.nestWalkStack ctx prog ds in
  mates <- S.reads(N.frameMates n) ;;
  grp <- nestGrowGroup ctx (C.hiAt ctx (List.length wp)) us ds mates [(n,cty)] ;;
  let act := stateActive st in
  let st := mkNestState (stateKeys st) (map (fun p => mkNestKey (fst p) us ds) grp ++ act) (stateCtorNfs st) in
  st <- nestFrame ctx ops rec wp (C.hiAt ctx (List.length wp)) us ds np grp st ;;
  ret (Nested (negb (kb =? 0)),mkNestState
    (if C.rootParams ctx ds then nestAcceptGroup us ds grp (stateKeys st) else stateKeys st)
    act (stateCtorNfs st)).
Definition nestContKey ctx ops rec prog kb n us ds np cty st : S.CheckCM (NestFieldKind * NestState) :=
  if existsb (keyEq (mkNestKey n us ds)) (stateActive st) then fail Invalid ActiveContainer(text("nested positivity: non valid occurrence of the datatypes being declared (an instantiation in progress, reached through reduction)"%string))
  else if C.rootParams ctx ds && existsb (keyEq (mkNestKey n us ds)) (stateKeys st) then ret (Nested (negb (kb =? 0)),st)
  else nestContNew ctx ops rec prog kb n us ds np cty st.
Definition nestCont ctx ops rec prog kb n us args st : S.CheckCM (NestFieldKind * NestState) :=
  q <- S.query(BD.unwrap Invalid NonValidOccurrence(text("nested positivity: non valid occurrence of the datatypes being declared"%string))(N.container n)) ;;
  guard (negb ((List.length args <? fst q) || negb (forallb
    (fun x => negb (nestOcc (C.ctxNames ctx) (C.ctxNumParams ctx) (C.hiAt ctx (List.length prog)) x)) (skipn (fst q) args)))) Invalid NonValidOccurrence(text("nested positivity: non valid occurrence of the datatypes being declared"%string)) ;;
  guard (negb (Name_eqb n quotName)) Invalid NonValidOccurrence(text("nested positivity: non valid occurrence of the datatypes being declared"%string)) ;;
  guard (forallb (fun x => (bvarBound x =? 0) && (fvarRange x <=? C.hiAt ctx (List.length prog))) (firstn (fst q) args)) Invalid ContainerLocalVariable(text("nested positivity: nested inductive datatypes parameters cannot contain local variables"%string)) ;;
  ni <- nestInstType ctx (C.hiAt ctx (List.length prog)) (mkNestKey n us (firstn (fst q) args)) ;;
  guard (List.length args =? fst q + fst ni) Invalid ContainerArity(text("nested positivity: type expected (a container instance that is not fully applied)"%string)) ;;
  nestContKey ctx ops rec prog kb n us (firstn (fst q) args) (fst q) (snd ni) st.
Fixpoint nestPos ops ctx fuel : Walk :=
  match fuel with 0 => fun _ _ _ _ _ => fail Unsupported PositivityFuel(text("nested positivity: fuel"%string))
  | S fuel => fun prog dep kb e st =>
    let hi := C.hiAt ctx (List.length prog) in
    w <- opWhnf ops dep e ;;
    if negb (nestOcc (C.ctxNames ctx) (C.ctxNumParams ctx) hi w) then
      ret (Ordinary,((if nestOcc (C.ctxNames ctx) (C.ctxNumParams ctx) hi e then w else e),st))
    else match w with
    | EForall a b =>
      guard (negb (nestOcc (C.ctxNames ctx) (C.ctxNumParams ctx) hi a)) Invalid NegativeOccurrence(text("nested positivity: non positive occurrence of the datatypes being declared"%string)) ;;
      q <- nestPos ops ctx fuel prog (S dep) (S kb) (instantiate1 b (EFVar dep a) 0) st ;;
      ret (fst q,(EForall a (abstract1 (fst (snd q)) dep 0),snd (snd q)))
    | _ => let args := getAppArgs w in
      match getAppFn w with
      | EFVar i _ =>
        h <- unwrap Invalid NonValidOccurrence(text("nested positivity: non valid occurrence of the datatypes being declared"%string)) (C.nestHoleAt ctx prog i) ;;
        arityGuard ctx prog args h ;;
        ret ((if i <? C.hiAt ctx 0 then (if kb =? 0 then Recursive (i-C.ctxNumParams ctx) else Reflexive (i-C.ctxNumParams ctx)) else InProgress),(w,st))
      | EConst n us =>
        guard (negb (Name_mem n (C.ctxNames ctx))) Invalid NonValidOccurrence(text("nested positivity: non valid occurrence of the datatypes being declared"%string)) ;;
        q <- nestCont ctx ops (nestPos ops ctx fuel) prog kb n us args st ;; ret (fst q,(w,snd q))
      | _ => fail Invalid NonValidOccurrence(text("nested positivity: non valid occurrence of the datatypes being declared"%string)) end end end.
Fixpoint nestRoot ops ctx holes css st : S.CheckCM (list (list (list NestFieldKind * Expr)) * NestState) :=
  match css with [] => ret ([],st) | cs::css =>
    q <- nestCtors ctx ops (fun crest => nestPos ops ctx (whnfWalkFuel crest)) [] (C.hiAt ctx 0)
      (map LParam (C.ctxLps ctx)) (C.ctxParams ctx) (C.ctxNames ctx) holes cs st ;;
    qs <- nestRoot ops ctx holes css (snd q) ;; ret (fst q::fst qs,snd qs) end.
Fixpoint nestSeeds ops ctx seeds st : S.CheckCM NestState :=
  match seeds with [] => ret st | (key,np)::ks =>
    let fuel := fold_left (fun a d => Nat.max a (whnfWalkFuel d)) (keyArgs key) fuelSlack in
    q <- nestInstType ctx (C.hiAt ctx 0) key ;;
    r <- nestContKey ctx ops (nestPos ops ctx fuel) [] 0 (keyName key) (keyLevels key) (keyArgs key) np (snd q) st ;;
    nestSeeds ops ctx ks (snd r) end.
Definition nestedBlockPositivity ops ctx css : S.CheckCM NestedPositivity :=
  holes <- S.query(BD.unwrap Internal MissingHole(text("nested positivity: a member is not a stored former"%string))(N.holes ctx)) ;;
  nestUniform ctx css ;;
  q <- nestRoot ops ctx holes css emptyState ;;
  ret (mkNestedPositivity (stateKeys (snd q)) (map (map fst) (fst q))
    (map (map snd) (fst q)) (stateCtorNfs (snd q))).
Fixpoint checkAbsCtorSorts ops ctx (cs : list (ConstantVal * nat)) (os : list (list NestFieldKind * Expr)) : S.CheckCM unit :=
  match cs,os with c::cs,o::os =>
    guard (allLevelParamsDefined (C.ctxLps ctx) (snd o)) Internal UndeclaredLevel(text("direct rec: a positivity normal form outside the block's level parameters"%string)) ;;
    xq <- unwrap Internal CtorTelescope(text("direct rec: abstracted constructor fields"%string)) (openPisAtFvars (snd c) (snd o) (C.hiAt ctx 0)) ;;
    checkStructFieldSortsI ops (B.levelIsProp (C.ctxSort ctx)) false (C.ctxSort ctx) (C.hiAt ctx 0) (fst xq) [] (snd c) ;;
    checkAbsCtorSorts ops ctx cs os
  | _,_ => ret tt end.
Fixpoint checkAbsCtorSortsAll ops ctx css oss : S.CheckCM unit :=
  match css,oss with cs::css,os::oss => checkAbsCtorSorts ops ctx cs os ;; checkAbsCtorSortsAll ops ctx css oss
  | _,_ => ret tt end.
Definition checkBlockPositivity ops p cvs css : S.CheckCM (list (list (list NestFieldKind)) * (list (list Expr) * NestState)) :=
  q <- blockNestCtx p cvs ;;
  let '(ctx,holes) := q in
  nestUniform ctx css ;;
  r <- nestRoot ops ctx holes css emptyState ;;
  checkAbsCtorSortsAll ops ctx css (fst r) ;;
  ret (map (map fst) (fst r),(map (map snd) (fst r),snd r)).

Section Correspondence.
Variable fe:SourceIndex.Indexed.
Definition realized ctx:=C.realize ctx(SourceIndex.find fe).
Lemma inst_same ctx hi key:S.Same fe(nestInstType ctx hi key)(D.nestInstType(realized ctx)hi key).
Proof. unfold nestInstType,D.nestInstType,realized;rewrite<-(BD.inst_same fe ctx hi key);apply S.query_same. Qed.
Lemma group_same ctx np cs:S.Same fe(nestGroupCtors ctx np cs)(D.nestGroupCtors(realized ctx)np cs).
Proof. unfold nestGroupCtors,D.nestGroupCtors,realized;rewrite<-(BD.group_same fe ctx np cs);apply S.query_same. Qed.
Lemma grow_same ctx hi us ds cs grp:S.Same fe(nestGrowGroup ctx hi us ds cs grp)(D.nestGrowGroup(realized ctx)hi us ds cs grp).
Proof. unfold nestGrowGroup,D.nestGrowGroup,realized;rewrite<-(BD.grow_same fe ctx hi us ds cs grp);apply S.query_same. Qed.
Lemma uniform_same ctx css:S.Same fe(nestUniform ctx css)(D.nestUniform(realized ctx)css).
Proof. unfold nestUniform,D.nestUniform,realized;rewrite C.uniform_exact;apply S.lift_same. Qed.
Lemma context_same p cvs:SourcePromiseMappedState.Mapped _ _ fe(BD.interpreted fe)
 (blockNestCtx p cvs)(D.blockNestCtx p cvs(SourceIndex.find fe)).
Proof. unfold blockNestCtx,D.blockNestCtx;apply SourcePromiseResult.query_mapped,BD.context_same. Qed.
Lemma unwrap_same A kind site msg(program:Q.Program(option A))found:
 Q.interpret _ program(SourceIndex.find fe)(SourceIndex.rawTable fe)=found->
 S.Same fe(S.query(BD.unwrap kind site msg program))(SourceDiagnosticBlockOps.unwrap kind site msg found).
Proof.
 intro Exact.
 assert(Shape:SourceDiagnosticBlockOps.unwrap kind site msg found=
 SD.lift(SourceDiagnosticBlockData.unwrap kind site msg found))by(destruct found;reflexivity).
 rewrite Shape,<-(BD.unwrap_same A fe kind site msg program found Exact);apply S.query_same.
Qed.
Lemma arity_same ctx prog args h:S.Same fe(arityGuard ctx prog args h)
 (SourceDiagnosticBlockOps.guard
 (forallb(fun x=>negb(nestOcc(ctxNames(realized ctx))(ctxNumParams(realized ctx))(hiAt(realized ctx)(List.length prog))x))args&&
 (List.length args+List.length(keyArgs(holeKey h))=?nestArity(realized ctx)(keyName(holeKey h))))
 Invalid NonValidOccurrence(text("nested positivity: non valid occurrence of the datatypes being declared"%string))).
Proof.
 unfold arityGuard;apply SourcePromiseQueryGuard.same;unfold arityTest,realized.
 rewrite C.hi_exact;cbn[C.realize ctxNames ctxNumParams].
 destruct(forallb _ args);[rewrite Q.bind_interpret,(N.arity_exact ctx);reflexivity|reflexivity].
Qed.
Definition Walks(r:Walk)(q:D.Walk):Prop:=forall prog dep kb e st,S.Same fe(r prog dep kb e st)(q prog dep kb e st).
Ltac step:=apply S.bind_same;[|intro].
Ltac ctxnorm:=unfold realized;rewrite ?C.hi_exact,?C.hole_exact,?C.normal_exact,?C.root_params_exact,?C.stack_exact;
 cbn[C.realize ctxNames ctxNumParams ctxLps ctxSort].
Theorem fields:forall r q,Walks r q->forall prog base n j cur st,
 S.Same fe(nestFields r prog base n j cur st)(D.nestFields q prog base n j cur st).
Proof.
 intros r q Same prog base n;induction n;intros j cur st;cbn[nestFields D.nestFields];[apply O.ret_same|].
 destruct cur;try apply O.fail_same;step;[apply Same|];step;[apply IHn|apply O.ret_same].
Qed.
Variables(r:O.Ops)(q:SourceDiagnosticBlockOps.Ops).
Hypothesis Same:O.Related fe r q.
Theorem ctors:forall ctx a b,(forall e,Walks(a e)(b e))->forall prog hi us ds names holes cs st,
 S.Same fe(nestCtors ctx r a prog hi us ds names holes cs st)(D.nestCtors(realized ctx) q fe b prog hi us ds names holes cs st).
Proof.
 intros ctx a b Rec prog hi us ds names holes cs;induction cs as[|[cv nf]cs IH];intro st;cbn[nestCtors D.nestCtors];ctxnorm;[apply O.ret_same|].
 step;[apply O.guard_same|];step;[apply O.unwrap_same|];step;[apply(O.related_infer fe r q Same)|];step;[apply(O.related_sort fe r q Same)|].
 apply S.bind_same;[apply fields,Rec|intros[ks[nds[cur st']]]];ctxnorm.
 step;[apply O.guard_same|];step;[apply O.guard_same|];step;[apply IH|apply O.ret_same].
Qed.
Theorem frame:forall ctx a b,Walks a b->forall prog hi us ds np grp st,
 S.Same fe(nestFrame ctx r a prog hi us ds np grp st)(D.nestFrame(realized ctx) q fe b prog hi us ds np grp st).
Proof.
 intros;unfold nestFrame,D.nestFrame;ctxnorm;step;[apply(O.related_infer fe r q Same)|];step;[apply group_same|];step;[apply ctors;intro;assumption|apply O.ret_same].
Qed.
Theorem new:forall ctx a b,Walks a b->forall prog kb n us ds np cty st,
 S.Same fe(nestContNew ctx r a prog kb n us ds np cty st)(D.nestContNew(realized ctx) q fe b prog kb n us ds np cty st).
Proof.
 intros;unfold nestContNew,D.nestContNew;ctxnorm.
 rewrite<-(N.mates_exact ctx(SourceIndex.find fe)(SourceIndex.rawTable fe)n).
 apply(SourcePromiseReadBind.same (list Name)(NestFieldKind*NestState)fe(N.frameMates n) _
   (fun mates=>SD.bind(D.nestGrowGroup(realized ctx)
      (C.hiAt ctx(List.length(C.nestWalkStack ctx prog ds)))us ds mates[(n,cty)])(fun grp=>
    SD.bind(D.nestFrame(realized ctx)q fe b(C.nestWalkStack ctx prog ds)
      (C.hiAt ctx(List.length(C.nestWalkStack ctx prog ds)))us ds np grp
      (mkNestState(stateKeys st)(map(fun p=>mkNestKey(fst p)us ds)grp++stateActive st)(stateCtorNfs st)))
      (fun later=>SD.ret(Nested(negb(kb=?0)),mkNestState
        (if C.rootParams ctx ds then nestAcceptGroup us ds grp(stateKeys later)else stateKeys later)
        (stateActive st)(stateCtorNfs later))))));intro mates.
 step;[apply grow_same|];step;[apply frame;assumption|apply O.ret_same].
Qed.
Theorem key:forall ctx a b,Walks a b->forall prog kb n us ds np cty st,
 S.Same fe(nestContKey ctx r a prog kb n us ds np cty st)(D.nestContKey(realized ctx) q fe b prog kb n us ds np cty st).
Proof.
 intros;unfold nestContKey,D.nestContKey;ctxnorm.
 destruct(existsb _ _);[apply O.fail_same|];destruct(andb _ _);[apply O.ret_same|apply new;assumption].
Qed.
Theorem cont:forall ctx a b,Walks a b->forall prog kb n us args st,
 S.Same fe(nestCont ctx r a prog kb n us args st)(D.nestCont(realized ctx) q fe b prog kb n us args st).
Proof.
 intros;unfold nestCont,D.nestCont;ctxnorm;step;[apply unwrap_same;apply N.container_exact|];step;[apply O.guard_same|];step;[apply O.guard_same|];step;[apply O.guard_same|].
 step;[apply inst_same|];step;[apply O.guard_same|apply key;assumption].
Qed.
Theorem pos:forall ctx fuel,Walks(nestPos r ctx fuel)(D.nestPos q fe(realized ctx) fuel).
Proof.
 intros ctx fuel;induction fuel as[|fuel IH];intros prog dep kb e st;cbn[nestPos D.nestPos];ctxnorm;[apply O.fail_same|].
 apply S.bind_same;[apply(O.related_whnf fe r q Same)|intro w];destruct(negb _);[apply O.ret_same|].
 destruct w as[bi|fi ann|u|name levels|first second|dom body|dom body|ty value body|lit|sn idx subject];cbn[getAppFn];try apply O.fail_same.
 - step;[apply O.unwrap_same|];step;[apply arity_same|apply O.ret_same].
 - step;[apply O.guard_same|];step;[apply cont;exact IH|apply O.ret_same].
 - destruct(getAppFn first);try apply O.fail_same.
   + step;[apply O.unwrap_same|];step;[apply arity_same|apply O.ret_same].
   + step;[apply O.guard_same|];step;[apply cont;exact IH|apply O.ret_same].
 - step;[apply O.guard_same|];step;[apply IH|apply O.ret_same].
Qed.
Theorem root:forall ctx holes css st,
 S.Same fe(nestRoot r ctx holes css st)(D.nestRoot q fe(realized ctx) holes css st).
Proof.
 intros ctx holes css;induction css as[|cs css IH];intro st;cbn[nestRoot D.nestRoot];ctxnorm;[apply O.ret_same|].
 step;[apply ctors;intro;apply pos|];step;[apply IH|apply O.ret_same].
Qed.
Theorem seeds:forall ctx seeds st,
 S.Same fe(nestSeeds r ctx seeds st)(D.nestSeeds q fe(realized ctx) seeds st).
Proof.
 intros ctx seeds;induction seeds as[|[key' np]seeds IH];intro st;cbn[nestSeeds D.nestSeeds];ctxnorm;[apply O.ret_same|].
 step;[apply inst_same|];step;[apply key,pos|apply IH].
Qed.
Theorem abstract_sorts:forall ctx cs os,
 S.Same fe(checkAbsCtorSorts r ctx cs os)(D.checkAbsCtorSorts q fe(realized ctx) cs os).
Proof.
 intros ctx cs;induction cs as[|[cv nf]cs IH];intros[|[ks e]os];cbn[checkAbsCtorSorts D.checkAbsCtorSorts];ctxnorm;try apply O.ret_same.
 step;[apply O.guard_same|];step;[apply O.unwrap_same|];step;[apply SourcePromiseBlockConstructors.fieldSorts_same;exact Same|apply IH].
Qed.
Theorem all_sorts:forall ctx css oss,
 S.Same fe(checkAbsCtorSortsAll r ctx css oss)(D.checkAbsCtorSortsAll q fe(realized ctx) css oss).
Proof.
 intros ctx css;induction css as[|cs css IH];intros[|os oss];cbn[checkAbsCtorSortsAll D.checkAbsCtorSortsAll];try apply O.ret_same.
 step;[apply abstract_sorts|apply IH].
Qed.
Theorem nested:forall ctx css,
 S.Same fe(nestedBlockPositivity r ctx css)(D.nestedBlockPositivity q fe(realized ctx) css).
Proof.
 intros;unfold nestedBlockPositivity,D.nestedBlockPositivity;step;[apply unwrap_same;apply N.holes_exact|];step;[apply uniform_same|];step;[apply root|apply O.ret_same].
Qed.
Theorem block:forall p cvs css,
 S.Same fe(checkBlockPositivity r p cvs css)(D.checkBlockPositivity q fe(SourceIndex.find fe)p cvs css).
Proof.
 intros;unfold checkBlockPositivity,D.checkBlockPositivity.
 eapply SourcePromiseMappedBind.same;[apply context_same|intros[ctx holes]].
 cbn[BD.interpreted fst snd].
 step;[apply uniform_same|];step;[apply root|];step;[apply all_sorts|apply O.ret_same].
Qed.
End Correspondence.
End SourcePromisePositivity.
Print Assumptions SourcePromisePositivity.pos.
Print Assumptions SourcePromisePositivity.block.
