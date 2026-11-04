(** Actual cached iota case-3 checks, in source order: comparison levels,
    parameter comparisons, cached constructor type, full constructor-spine
    certification and canonical indices. Stored-type/comparand frames are
    explicit syntactic input obligations, separate from recursive calls. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax LevelCompare BlockInstall SourceIndex IotaExecution
  CoreReduction CoreKnot CoreFuelMonotonicity ResultRefinement IotaRefinement ListInstantiation
  SourceFrame CachedState CachedInvariant CachedCoreCalls CachedFramedCalls CachedLevels
  CachedSyntaxEffects CachedStored CachedStoredEffects CachedIotaLists CachedIotaCertificates.
Import ListNotations.
Unset Implicit Arguments.
Module CachedFireCheck.
Import BlockInstallation SourceFrame CachedState CachedInvariant ResultRefinement IotaExecution.
Definition neverPropF fe cvj us:=match getAppFn(piResult(cv_type cvj))with
  |EConst T _=>match SourceIndex.find fe T with
    |Some(CIInd cvT caps)=>(length(cv_lparams cvT)=?length us)&&capsNeverZero(cv_lparams cvT)us caps
    |_=>false end|_=>false end.
Definition case3F fe rl cvj us:=negb(rr_k rl)&&negb(neverPropF fe cvj us).
Lemma case_corresponds:forall fe env,(forall n,SourceIndex.find fe n=Env_find env n) ->
  forall rl cvj us,case3F fe rl cvj us=iotaCase3 env rl cvj us.
Proof. intros;unfold case3F,neverPropF,iotaCase3,iotaCtorNeverProp;destruct(getAppFn(piResult(cv_type cvj)));try reflexivity;rewrite H;reflexivity. Qed.
Definition levelsI rl lps us cvjLps:CheckCM(list Level):=retC(match rr_fire rl with
  |FireNested lvls _=>map(UniverseCompare.subst lps us)lvls
  |FirePlain=>map(fun p=>UniverseCompare.subst lps us(LParam p))cvjLps end).
Definition paramsI rl lps us args rP:CheckCM(list Expr):=match rr_fire rl with
  |FireNested _ pins=>CachedIotaLists.pinArgsI lps us(firstn rP args)(rP-1)pins
  |FirePlain=>retC(firstn(rr_ctorParams rl)args)end.
Lemma levels_effect:forall rl lps us cvjLps args rP s,levelsI rl lps us cvjLps s=
  ret(fst(recFireComparands rl lps us cvjLps args rP),s).
Proof. intros;unfold levelsI,recFireComparands;destruct(rr_fire rl);reflexivity. Qed.
Lemma params_effect:forall rl lps us cvjLps args rP s,paramsI rl lps us args rP s=
  ret(snd(recFireComparands rl lps us cvjLps args rP),s).
Proof. intros;unfold paramsI,recFireComparands;destruct(rr_fire rl);[reflexivity|apply CachedIotaLists.pins]. Qed.
Definition levelListI ls rs:CheckCM bool:=bindC(CachedLevels.isEquivListLM ls rs)(fun o=>fun s=>
  b<-liftFueled UniverseMismatch o;;ret(b,s)).
Definition tailI r fe d cj usj mI rP cnP args margs:CheckCM bool:=
  bindC(CachedStored.constTyAtM fe cj usj)(fun ty=>
  bindC(CachedIotaCertificates.fullI r d ty margs)(fun cert=>if cert then
    CachedIotaLists.indexI r d mI rP cnP ty margs(skipn rP(firstn mI args))else retC false)).
Definition tail r env d cvj usj mI rP cnP args margs:Result bool:=
  let ty:=instantiateLevels(cv_lparams cvj)usj(cv_type cvj)in
  cert<-iotaCertsFull(CoreReduction.checkerOps r)env d ty margs;;if cert then
    iotaIndexOk(CoreReduction.checkerOps r)env d mI rP cnP ty margs(skipn rP(firstn mI args))else ret false.
Definition fireCheckI mode r fe d cv mI rP rl cj cvj us usj args margs:CheckCM bool:=
  if verifiedChecks mode then
    bindC(levelsI rl(cv_lparams cv)us(cv_lparams cvj))(fun cmpLvls=>
    if case3F fe rl cvj cmpLvls then
      bindC(levelListI usj cmpLvls)(fun levelOk=>if levelOk then
      bindC(paramsI rl(cv_lparams cv)us args rP)(fun cmpArgs=>
      bindC(CachedIotaLists.defEqListI r d(firstn(rr_ctorParams rl)margs)cmpArgs)(fun paramsOk=>if paramsOk then
        tailI r fe d cj usj mI rP(rr_ctorParams rl)args margs else retC false))
      else retC false)
    else retC true)
  else retC true.
Lemma take_frames:forall d xs,Forall(Frame d)xs ->forall n,Forall(Frame d)(firstn n xs).
Proof. intros d xs hs;induction hs;intros[|n];cbn[firstn];try constructor;auto. Qed.
Section Simulation.
Variables(mode:CheckMode)(env:Env)(fe:SourceIndex.Indexed)(r:CachedCoreCalls.CoreFnsI).
Hypothesis lookup:forall n,SourceIndex.find fe n=Env_find env n.
Hypothesis calls:CachedFramedCalls.Related mode env r.
Lemma level_list:forall s ls rs b out,CSOK mode env s ->levelListI ls rs s=ret(b,out) ->
  CSOK mode env out /\liftFueled UniverseMismatch(UniverseCompare.isEquivList ls rs)=ret b.
Proof.
  intros s ls rs b out hs hr;unfold levelListI,bindC in hr;apply bind_ok in hr as[[o post][he hr]];cbn[fst snd]in hr.
  destruct(CachedSyntaxEffects.equivalence_list ls rs mode env s o post hs he)as[hp ho];subst o.
  apply bind_ok in hr as[v[hv hr]];inversion hr;subst;auto.
Qed.
Lemma tail_simulation:forall s d cj cvj np nf usj mI rP cnP args margs v out,
  Env_find env cj=Some(CICtor cvj np nf) ->CSOK mode env s ->
  Frame d(instantiateLevels(cv_lparams cvj)usj(cv_type cvj)) ->Forall(Frame d)args ->Forall(Frame d)margs ->
  tailI r fe d cj usj mI rP cnP args margs s=ret(v,out) ->CSOK mode env out /\exists fuel,
    tail(CoreKnot.pureKnot mode fuel)env d cvj usj mI rP cnP args margs=ret v.
Proof.
  intros s d cj cvj np nf usj mI rP cnP args margs v out hctor hs hty ha hm hr.
  unfold tailI,bindC in hr;apply bind_ok in hr as[[ty s1][ht hr]];cbn[fst snd]in hr.
  destruct(CachedStoredEffects.types mode env fe lookup s cj usj ty s1 hs ht)as[hs1 htype].
  unfold CachedStored.typeAt in htype;rewrite hctor in htype;inversion htype;subst ty.
  apply bind_ok in hr as[[cert s2][hc hr]];cbn[fst snd]in hr.
  destruct(CachedIotaCertificates.simulation mode env r calls margs s1 d
    (instantiateLevels(cv_lparams cvj)usj(cv_type cvj))[]cert s2 hs1 hty hm hc)as[hs2[fc hpc]].
  rewrite ListInstantiation.ListInstantiation.instantiateList_nil in hpc.
  destruct cert.
  - assert(hi:Forall(Frame d)(skipn rP(firstn mI args)))by(apply CachedIotaLists.skip_frames,take_frames;exact ha).
    destruct(CachedIotaLists.canonical_index mode env r calls s2 d mI rP cnP
      (instantiateLevels(cv_lparams cvj)usj(cv_type cvj))margs(skipn rP(firstn mI args))v out hs2 hty hm hi hr)as[ho[fi hpi]].
    split;[exact ho|exists(Nat.max fc fi)];unfold tail.
    rewrite(IotaRefinement.certificates _ _(checker_refines _ _(CoreFuelMonotonicity.all_slots fc(Nat.max fc fi)(Nat.le_max_l fc fi)mode))margs env d _ true hpc);cbn[bind ret].
    exact(IotaRefinement.index _ _(checker_refines _ _(CoreFuelMonotonicity.all_slots fi(Nat.max fc fi)(Nat.le_max_r fc fi)mode))env d mI rP cnP _ margs _ v hpi).
  - inversion hr;subst;split;[exact hs2|exists fc];unfold tail;rewrite hpc;reflexivity.
Qed.
Lemma tail_mono:forall f F,f<=F ->forall d cvj usj mI rP cnP args margs,
  Refines(tail(CoreKnot.pureKnot mode f)env d cvj usj mI rP cnP args margs)
    (tail(CoreKnot.pureKnot mode F)env d cvj usj mI rP cnP args margs).
Proof.
  intros;unfold tail;apply bind_refines.
  - apply IotaRefinement.certificates;apply checker_refines;apply CoreFuelMonotonicity.all_slots;exact H.
  - intros[];[apply IotaRefinement.index;apply checker_refines;apply CoreFuelMonotonicity.all_slots;exact H|apply reflexive].
Qed.
Theorem simulation:forall s d cv mI rP rl cj cvj np nf us usj args margs v out,
  Env_find env cj=Some(CICtor cvj np nf) ->CSOK mode env s ->
  Frame d(instantiateLevels(cv_lparams cvj)usj(cv_type cvj)) ->Forall(Frame d)args ->Forall(Frame d)margs ->
  Forall(Frame d)(snd(recFireComparands rl(cv_lparams cv)us(cv_lparams cvj)args rP)) ->
  fireCheckI mode r fe d cv mI rP rl cj cvj us usj args margs s=ret(v,out) ->
  CSOK mode env out /\exists fuel,
    fireCheck mode(CoreReduction.checkerOps(CoreKnot.pureKnot mode fuel))env d cv mI rP rl cvj us usj args margs=ret v.
Proof.
  intros s d cv mI rP rl cj cvj np nf us usj args margs v out hctor hs ht ha hm hcmp hr.
  unfold fireCheckI in hr;unfold fireCheck;destruct(verifiedChecks mode);cbn[andb];
    [|inversion hr;subst;split;[exact hs|exists 0;reflexivity]].
  unfold bindC in hr;rewrite(levels_effect rl(cv_lparams cv)us(cv_lparams cvj)args rP s)in hr;cbn[bind ret fst snd]in hr.
  rewrite(case_corresponds fe env lookup)in hr.
  destruct(iotaCase3 env rl cvj(fst(recFireComparands rl(cv_lparams cv)us(cv_lparams cvj)args rP)));
    [|inversion hr;subst;split;[exact hs|exists 0;reflexivity]].
  apply bind_ok in hr as[[levelOk s1][hl hr]];cbn[fst snd]in hr.
  destruct(level_list s usj _ levelOk s1 hs hl)as[hs1 hlevel].
  destruct levelOk;[|inversion hr;subst;split;[exact hs1|exists 0;rewrite hlevel;reflexivity]].
  rewrite(params_effect rl(cv_lparams cv)us(cv_lparams cvj)args rP s1)in hr;cbn[bind ret fst snd]in hr.
  apply bind_ok in hr as[[paramsOk s2][hp hr]];cbn[fst snd]in hr.
  destruct(CachedIotaLists.list_comparison mode env r calls(firstn(rr_ctorParams rl)margs)
    (snd(recFireComparands rl(cv_lparams cv)us(cv_lparams cvj)args rP))s1 d paramsOk s2 hs1(take_frames d margs hm _)hcmp hp)as[hs2[fp hparams]].
  destruct paramsOk.
  - destruct(tail_simulation s2 d cj cvj np nf usj mI rP(rr_ctorParams rl)args margs v out hctor hs2 ht ha hm hr)as[ho[ft htail]].
    split;[exact ho|exists(Nat.max fp ft)];rewrite hlevel;cbn[bind ret].
    rewrite(IotaRefinement.list_equality _ _(checker_refines _ _(CoreFuelMonotonicity.all_slots fp(Nat.max fp ft)(Nat.le_max_l fp ft)mode))_ _ env d true hparams);cbn[bind ret].
    exact(tail_mono ft(Nat.max fp ft)(Nat.le_max_r fp ft)d cvj usj mI rP(rr_ctorParams rl)args margs v htail).
  - inversion hr;subst;split;[exact hs2|exists fp];rewrite hlevel;cbn[bind ret];rewrite hparams;reflexivity.
Qed.
End Simulation.
End CachedFireCheck.

Print Assumptions CachedFireCheck.simulation.
