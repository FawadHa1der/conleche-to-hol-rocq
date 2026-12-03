(* The literal positivity state machine with a separate cached-core state.
   NestState remains an explicit result; the monadic state carries only
   CState. Recursive parameters below are the source's smaller walk. *)
open Con_leche;;
open Source_actual_cached_knot;;
open Source_cached_calls;;
open Source_cached_invariant;;
open Source_cached_call_composition;;
open Source_cached_bulk_leaf_simulation;;
open Source_cached_install_guards;;
open Source_cached_inference_operations;;
open Source_cached_memo_lanes;;
open Source_fuel_run_composition;;
open Source_nest_records;;
open Source_nest_syntax;;
open Source_nest_context;;
open Source_nest_fields;;
open Source_nest_frames;;
open Source_nest_walk;;
open Source_block_telescope;;
open Source_declaration_checks;;
open Source_inference;;
open Source_lambda;;
let SOURCE_ACTUAL_CACHED_NEST_FIELDS = new_recursive_definition num_RECURSION
 `(!rec prog base j cur nest.
   source_actualCachedNestFields 0 rec prog base j cur nest=source_cachedPure([],([],(cur,nest)))) /\
  (!n rec prog base j cur nest.source_actualCachedNestFields(SUC n)rec prog base j cur nest=
   match cur with EForall a b ->
    source_cachedBind(rec prog(base+j)0 a nest)(\q.
    source_cachedBind(source_actualCachedNestFields n rec prog base(SUC j)
     (source_inst1(EFVar(base+j)a)0 b)(SND(SND q)))(\qs.
     source_cachedPure(CONS(FST q)(FST qs),(CONS(FST(SND q))(FST(SND qs)),SND(SND qs)))))
   | _ -> source_cachedThrow(MK_source_error SourceInvalid SourceCtorTelescope))`;;
let SOURCE_ACTUAL_CACHED_NEST_CTORS = new_recursive_definition list_RECURSION
 `(!fuel mode fe ctx rec prog hi us ds names holes nest.
   source_actualCachedNestCtors [] fuel mode fe ctx rec prog hi us ds names holes nest=source_cachedPure([],nest)) /\
  (!c cs fuel mode fe ctx rec prog hi us ds names holes nest.
   source_actualCachedNestCtors(CONS c cs)fuel mode fe ctx rec prog hi us ds names holes nest=
   source_cachedBind(source_cachedRequire(source_nameNodup(cv_lparams(FST c)))SourceInvalid SourceDuplicateLevels)(\unused.
   source_cachedBind(source_cachedLift(source_unwrap SourceInvalid SourceContainerParameters
    (source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams(FST c))us(cv_type(FST c))))))(\crest.
   source_cachedBind(source_cachedCallInfer(source_actualCachedKnot fuel mode fe)hi crest)(\ty.
   source_cachedBind(source_cachedEnsureSort(source_actualCachedKnot fuel mode fe)hi ty)(\u.
   source_cachedBind(source_actualCachedNestFields(SND c)(rec crest)prog hi 0 crest nest)(\q.
    let ks=FST q in let nds=FST(SND q) in let cur=FST(SND(SND q)) in let st0=SND(SND(SND q)) in
   source_cachedBind(source_cachedRequire(~EX(\i.~source_kindOrdinary(source_getDefault ks i SourceOrdinary) /\
    source_structUsedLater(source_closeTelescope nds hi cur)0 i)(list_of_seq I(SND c)))
    SourceInvalid SourceDependentRecursiveField)(\unused.
   source_cachedBind(source_cachedRequire(source_nestResHead cur /\
    ALL(\x.~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)hi x)(getAppArgs cur))
    SourceInvalid SourceCtorReturn)(\unused.
    let st1=SourceNestState(source_stateKeys st0)(source_stateActive st0)
      (APPEND(source_stateCtorNfs st0)[source_nestCtorNf ctx prog hi us ds(FST c)nds cur]) in
   source_cachedBind(source_actualCachedNestCtors cs fuel mode fe ctx rec prog hi us ds names holes st1)(\qs.
    source_cachedPure(CONS(ks,source_closeTelescope nds hi cur)(FST qs),SND qs))))))))))`;;
let SOURCE_ACTUAL_CACHED_NEST_FRAME = new_definition
 `source_actualCachedNestFrame fuel mode fe ctx rec prog hi us ds np grp nest=
   source_cachedBind(source_cachedCallInfer(source_actualCachedKnot fuel mode fe)hi
    (mkAppN(EConst(FST(source_getDefault grp 0(NAnon,ESort LZero)))us)ds))(\unused.
    let prog'=APPEND(REVERSE(MAP(\p.SourceNestHole(SourceNestKey(FST p)us ds)hi)grp))prog in
   source_cachedBind(source_cachedLift(source_nestGroupCtors ctx np(MAP FST grp)))(\cs.
   source_cachedBind(source_actualCachedNestCtors cs fuel mode fe ctx(\unused.rec)prog'(hi+LENGTH grp)
    us ds(MAP FST grp)(source_mapIdx(\i p.EFVar(hi+i)(SND p))grp)nest)(\q.source_cachedPure(SND q))))`;;
let SOURCE_ACTUAL_CACHED_NEST_CONT_NEW = new_definition
 `source_actualCachedNestContNew fuel mode fe ctx rec prog kb n us ds np cty nest=
   let wp=source_nestWalkStack ctx prog ds in
   source_cachedBind(source_cachedLift(source_nestGrowGroup ctx(source_hiAt ctx(LENGTH wp))
    us ds(source_nestFrameMates ctx n)[(n,cty)]))(\grp.
    let act=source_stateActive nest in
    let st0=SourceNestState(source_stateKeys nest)(APPEND(MAP(\p.SourceNestKey(FST p)us ds)grp)act)
     (source_stateCtorNfs nest) in
   source_cachedBind(source_actualCachedNestFrame fuel mode fe ctx rec wp(source_hiAt ctx(LENGTH wp))
    us ds np grp st0)(\st1.source_cachedPure(SourceNested(~(kb=0)),
     SourceNestState(if source_rootParams ctx ds then source_nestAcceptGroup us ds grp(source_stateKeys st1)
       else source_stateKeys st1)act(source_stateCtorNfs st1))))`;;
let SOURCE_ACTUAL_CACHED_NEST_CONT_KEY = new_definition
 `source_actualCachedNestContKey fuel mode fe ctx rec prog kb n us ds np cty nest=
   if EX(source_nestKeyEq(SourceNestKey n us ds))(source_stateActive nest)
    then source_cachedThrow(MK_source_error SourceInvalid SourceActiveContainer)
   else if source_rootParams ctx ds /\ EX(source_nestKeyEq(SourceNestKey n us ds))(source_stateKeys nest)
    then source_cachedPure(SourceNested(~(kb=0)),nest)
   else source_actualCachedNestContNew fuel mode fe ctx rec prog kb n us ds np cty nest`;;
let SOURCE_ACTUAL_CACHED_NEST_CONT = new_definition
 `source_actualCachedNestCont fuel mode fe ctx rec prog kb n us args nest=
   source_cachedBind(source_cachedLift(source_unwrap SourceInvalid SourceNonValidOccurrence(source_nestContainer ctx n)))(\q.
   source_cachedBind(source_cachedRequire(~(LENGTH args<FST q) /\
    ALL(\x.~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))x)
      (source_drop(FST q)args))SourceInvalid SourceNonValidOccurrence)(\unused.
   source_cachedBind(source_cachedRequire(~(n=quotName))SourceInvalid SourceNonValidOccurrence)(\unused.
   source_cachedBind(source_cachedRequire(ALL(\x.source_bvarBound x=0 /\ source_fvarRange x<=source_hiAt ctx(LENGTH prog))
    (source_take(FST q)args))SourceInvalid SourceContainerLocalVariable)(\unused.
   source_cachedBind(source_cachedLift(source_nestInstType ctx(source_hiAt ctx(LENGTH prog))
    (SourceNestKey n us(source_take(FST q)args))))(\ni.
   source_cachedBind(source_cachedRequire(LENGTH args=FST q+FST ni)SourceInvalid SourceContainerArity)(\unused.
    source_actualCachedNestContKey fuel mode fe ctx rec prog kb n us(source_take(FST q)args)(FST q)(SND ni)nest))))))`;;
let SOURCE_ACTUAL_CACHED_NEST_POS = new_recursive_definition num_RECURSION
 `(!checkFuel mode fe ctx prog dep kb e nest.source_actualCachedNestPos 0 checkFuel mode fe ctx prog dep kb e nest=
    source_cachedThrow(MK_source_error SourceUnsupported SourcePositivityFuel)) /\
  (!walkFuel checkFuel mode fe ctx prog dep kb e nest.
   source_actualCachedNestPos(SUC walkFuel)checkFuel mode fe ctx prog dep kb e nest=
   let hi=source_hiAt ctx(LENGTH prog) in
   source_cachedBind(source_cachedCallWhnf(source_actualCachedKnot checkFuel mode fe)dep e)(\w.
   if ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)hi w then
    source_cachedPure(SourceOrdinary,((if source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)hi e then w else e),nest))
   else match w with EForall a b ->
    source_cachedBind(source_cachedRequire(~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)hi a)
     SourceInvalid SourceNegativeOccurrence)(\unused.
    source_cachedBind(source_actualCachedNestPos walkFuel checkFuel mode fe ctx prog(SUC dep)(SUC kb)
     (source_inst1(EFVar dep a)0 b)nest)(\q.
     source_cachedPure(FST q,(EForall a(source_abstract1 dep 0(FST(SND q))),SND(SND q)))))
   | _ -> let args=getAppArgs w in match getAppFn w with
     EFVar i ty -> source_cachedBind(source_cachedLift(source_unwrap SourceInvalid SourceNonValidOccurrence
      (source_nestHoleAt ctx prog i)))(\h.
     source_cachedBind(source_cachedRequire
      (ALL(\x.~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)hi x)args /\
       LENGTH args+LENGTH(source_keyArgs(source_holeKey h))=source_nestArity ctx(source_keyName(source_holeKey h)))
      SourceInvalid SourceNonValidOccurrence)(\unused.
      source_cachedPure((if i<source_hiAt ctx 0 then
        (if kb=0 then SourceRecursive(i-source_ctxNumParams ctx) else SourceReflexive(i-source_ctxNumParams ctx))
       else SourceInProgress),(w,nest))))
     | EConst n us -> source_cachedBind(source_cachedRequire(~MEM n(source_ctxNames ctx))SourceInvalid SourceNonValidOccurrence)(\unused.
       source_cachedBind(source_actualCachedNestCont checkFuel mode fe ctx
        (source_actualCachedNestPos walkFuel checkFuel mode fe ctx)prog kb n us args nest)(\q.
        source_cachedPure(FST q,(w,SND q))))
     | _ -> source_cachedThrow(MK_source_error SourceInvalid SourceNonValidOccurrence)))`;;
let SOURCE_ACTUAL_CACHED_NEST_ZERO = prove
 (`!checkFuel mode fe ctx prog dep kb e nest st result next.
   ~(source_actualCachedNestPos 0 checkFuel mode fe ctx prog dep kb e nest st=INR(result,next))`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_NEST_POS;SOURCE_CACHED_THROW_NO_RUN]);;
let SOURCE_ACTUAL_CACHED_NEST_ACTIVE = prove
 (`!fuel mode fe ctx rec prog kb n us ds np cty nest st.
   EX(source_nestKeyEq(SourceNestKey n us ds))(source_stateActive nest) ==>
   source_actualCachedNestContKey fuel mode fe ctx rec prog kb n us ds np cty nest st=
    INL(MK_source_error SourceInvalid SourceActiveContainer)`,
  SIMP_TAC[SOURCE_ACTUAL_CACHED_NEST_CONT_KEY;SOURCE_CACHED_THROW]);;
let SOURCE_ACTUAL_CACHED_NEST_REUSE = prove
 (`!fuel mode fe ctx rec prog kb n us ds np cty nest st.
   ~EX(source_nestKeyEq(SourceNestKey n us ds))(source_stateActive nest) /\
   source_rootParams ctx ds /\ EX(source_nestKeyEq(SourceNestKey n us ds))(source_stateKeys nest) ==>
   source_actualCachedNestContKey fuel mode fe ctx rec prog kb n us ds np cty nest st=
    INR((SourceNested(~(kb=0)),nest),st)`,
  SIMP_TAC[SOURCE_ACTUAL_CACHED_NEST_CONT_KEY;SOURCE_CACHED_PURE]);;
let SOURCE_ACTUAL_CACHED_NEST_ORDINARY = prove
 (`!walkFuel checkFuel mode fe ctx prog dep kb e nest st w next.
   source_cachedCallWhnf(source_actualCachedKnot checkFuel mode fe)dep e st=INR(w,next) /\
   ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))w ==>
   source_actualCachedNestPos(SUC walkFuel)checkFuel mode fe ctx prog dep kb e nest st=
    INR((SourceOrdinary,((if source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)
      (source_hiAt ctx(LENGTH prog))e then w else e),nest)),next)`,
  SIMP_TAC[SOURCE_ACTUAL_CACHED_NEST_POS;LET_DEF;LET_END_DEF;SOURCE_CACHED_BIND;
   SOURCE_BIND_INR;FST;SND;SOURCE_CACHED_PURE]);;
let SOURCE_ACTUAL_CACHED_NEST_ORDINARY_SIMULATION = prove
 (`!walkFuel checkFuel mode env fe ctx prog dep kb e nest st w next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   source_frame dep e /\ source_cachedOK mode env st /\
   source_cachedCallWhnf(source_actualCachedKnot checkFuel mode fe)dep e st=INR(w,next) /\
   ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))w ==>
   source_cachedOK mode env next /\ source_frame dep w /\
   source_fuelRuns(\f.source_nestPos(source_pureKnot mode f)env ctx(SUC walkFuel)prog dep kb e nest)
    (SourceOrdinary,((if source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)
     (source_hiAt ctx(LENGTH prog))e then w else e),nest))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\ source_frame dep w /\
   source_fuelRuns(\f.source_call_whnf(source_pureKnot mode f)env dep e)w`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_KNOT_SIMULATION;SOURCE_CACHED_WHNF_RUN_LOCAL];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_FUEL_RUNS] THEN ASM_MESON_TAC[SOURCE_FUEL_RUNS;SOURCE_NEST_POS_ORDINARY]);;
let source_actual_cached_nest_machine_theorems=[
 "SOURCE_ACTUAL_CACHED_NEST_ZERO",SOURCE_ACTUAL_CACHED_NEST_ZERO;
 "SOURCE_ACTUAL_CACHED_NEST_ACTIVE",SOURCE_ACTUAL_CACHED_NEST_ACTIVE;
 "SOURCE_ACTUAL_CACHED_NEST_REUSE",SOURCE_ACTUAL_CACHED_NEST_REUSE;
 "SOURCE_ACTUAL_CACHED_NEST_ORDINARY",SOURCE_ACTUAL_CACHED_NEST_ORDINARY;
 "SOURCE_ACTUAL_CACHED_NEST_ORDINARY_SIMULATION",SOURCE_ACTUAL_CACHED_NEST_ORDINARY_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED NEST MACHINE VERIFIED] %s\n%!" name)source_actual_cached_nest_machine_theorems;;
