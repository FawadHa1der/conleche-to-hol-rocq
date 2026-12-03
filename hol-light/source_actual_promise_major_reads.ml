(* Literal K/eta/And rescue with ordered promise reads. Only the four
   recursive core lanes are parameters of the operational body. Local
   refinement hypotheses below belong to the later six-slot induction;
   they are not guards, worker assumptions or proof acceptance claims. *)
open Con_leche;;
open Source_inference;;
open Source_refinement_inference;;
open Source_cached_calls;;
open Source_cached_proof_irrelevance;;
open Source_cached_comparison_lists;;
open Source_cached_fabrication;;
open Source_cached_major_rescue;;
open Source_actual_promise_protocol;;
open Source_actual_promise_force;;
open Source_actual_promise_index_reads;;
open Source_actual_promise_state_composition;;
open Source_actual_promise_core_spine;;
open Source_actual_promise_projection_reads;;
open Source_actual_promise_iota_firing;;
let SOURCE_PROMISE_IS_CTOR = new_definition
 `source_promiseIsCtor fe size sync actor e=match getAppFn e with
   EConst c us -> source_promiseBind(source_promiseFindCached fe size sync actor c)
    (\info.source_promiseLift(source_cachedPure(match info with SOME(CICtor cv np nf)->T | _->F)))
  | _ -> source_promiseLift(source_cachedPure F)`;;
let SOURCE_PROMISE_IS_CTOR_REFINES = prove
 (`!fe size sync actor e.source_promiseRefines size sync(source_promiseIsCtor fe size sync actor e)
   (\slots.source_cachedPure(source_indexedIsCtorApp(source_promiseIndex fe slots)e))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_PROMISE_IS_CTOR;SOURCE_INDEXED_IS_CTOR_APP] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn e`(cases "kexpr")) THEN
  TRY(REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES]) THEN
  REWRITE_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_BIND;SOURCE_PROMISE_FIND_CACHED;
    SOURCE_PROMISE_LIFT;SOURCE_CACHED_PURE;distinctness "sum";injectivity "sum";PAIR_EQ] THEN
  MESON_TAC[SOURCE_PROMISE_INDEX_FIND_PROGRESS;SOURCE_PROMISE_INDEX_FIND_FINAL;
    SOURCE_FORCE_RUN;SOURCE_FORCE_RUN_APPEND;SOURCE_FORCE_RUN_GOOD]);;
let SOURCE_PROMISE_PROJ_GUARDS = new_recursive_definition list_RECURSION
 `(!fe size sync actor tn good.source_promiseProjGuards [] fe size sync actor tn good=
    source_promiseLift(source_cachedPure T)) /\
  (!j rest fe size sync actor tn good.source_promiseProjGuards(CONS j rest)fe size sync actor tn good=
    source_promiseBind(source_promiseProjCached fe size sync actor tn j)
     (\entry.if good entry then source_promiseProjGuards rest fe size sync actor tn good
       else source_promiseLift(source_cachedPure F)))`;;
let SOURCE_PROMISE_PROJ_GUARDS_REFINES = prove
 (`!js fe size sync actor tn good.source_promiseRefines size sync
   (source_promiseProjGuards js fe size sync actor tn good)
   (\slots.source_cachedPure(ALL(\j.good(source_indexedFindProj(source_promiseIndex fe slots)tn j))js))`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_PROMISE_PROJ_GUARDS;ALL;SOURCE_PROMISE_LIFT_REFINES];
    REWRITE_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_PROJ_GUARDS;SOURCE_PROMISE_BIND;
      SOURCE_PROMISE_LIFT;SOURCE_CACHED_PURE;ALL;distinctness "sum";injectivity "sum";PAIR_EQ] THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THEN
    ASM_MESON_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_PROJ_CACHED_REFINES;
      SOURCE_FORCE_RUN;SOURCE_FORCE_RUN_APPEND;SOURCE_FORCE_RUN_GOOD]]);;
let SOURCE_PROMISE_PROOF_TYPE = new_definition
 `source_promiseProofType io wh d e=source_promiseBind(io d e)(\ty.
   source_promiseBind(io d ty)(wh d))`;;
let SOURCE_PROMISE_PROOF_TYPE_REFINES = prove
 (`!size sync io wh r.
   (!d e.source_promiseRefines size sync(io d e)(\slots.source_cachedCallIO(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)(\slots.source_cachedCallWhnf(r slots)d e)) ==>
   !d e.source_promiseRefines size sync(source_promiseProofType io wh d e)
    (\slots.source_cachedProofType(r slots)d e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_PROOF_TYPE;SOURCE_CACHED_PROOF_TYPE] THEN
  MATCH_MP_TAC SOURCE_PROMISE_BIND_REFINES THEN ASM_REWRITE_TAC[] THEN
  GEN_TAC THEN MATCH_MP_TAC SOURCE_PROMISE_BIND_REFINES THEN ASM_REWRITE_TAC[]);;
let SOURCE_PROMISE_PROOF_IRREL_RIGHT = new_definition
 `source_promiseProofIrrelRight io wh d b left=source_promiseBind(source_promiseProofType io wh d b)
   (\sb.match sb with ESort v -> source_promiseBind(source_promiseLift(source_cachedCompareLevel v LZero))
     (\right.source_promiseLift(source_cachedPure(left /\ right)))
    | _ -> source_promiseLift(source_cachedPure F))`;;
let SOURCE_PROMISE_PROOF_IRREL_RIGHT_REFINES = prove
 (`!size sync io wh r.
   (!d e.source_promiseRefines size sync(io d e)(\slots.source_cachedCallIO(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)(\slots.source_cachedCallWhnf(r slots)d e)) ==>
   !d b left.source_promiseRefines size sync(source_promiseProofIrrelRight io wh d b left)
    (\slots.source_cachedProofIrrelRight(r slots)d b left)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_PROOF_IRREL_RIGHT;SOURCE_CACHED_PROOF_IRREL_RIGHT] THEN
  MATCH_MP_TAC SOURCE_PROMISE_BIND_REFINES THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_PROMISE_PROOF_TYPE_REFINES];X_GEN_TAC `sb:kexpr`] THEN
  STRUCT_CASES_TAC(ISPEC `sb:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES] THEN
  MATCH_MP_TAC SOURCE_PROMISE_BIND_REFINES THEN REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES]);;
let SOURCE_PROMISE_PROOF_IRREL = new_definition
 `source_promiseProofIrrel io wh d a b=source_promiseBind(source_promiseProofType io wh d a)
   (\sa.match sa with ESort u -> source_promiseBind(source_promiseLift(source_cachedCompareLevel u LZero))
     (source_promiseProofIrrelRight io wh d b)
    | _ -> source_promiseLift(source_cachedPure F))`;;
let SOURCE_PROMISE_PROOF_IRREL_REFINES = prove
 (`!size sync io wh r.
   (!d e.source_promiseRefines size sync(io d e)(\slots.source_cachedCallIO(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)(\slots.source_cachedCallWhnf(r slots)d e)) ==>
   !d a b.source_promiseRefines size sync(source_promiseProofIrrel io wh d a b)
    (\slots.source_cachedProofIrrel(r slots)d a b)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_PROOF_IRREL;SOURCE_CACHED_PROOF_IRREL] THEN
  MATCH_MP_TAC SOURCE_PROMISE_BIND_REFINES THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_PROMISE_PROOF_TYPE_REFINES];X_GEN_TAC `sa:kexpr`] THEN
  STRUCT_CASES_TAC(ISPEC `sa:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES] THEN
  MATCH_MP_TAC SOURCE_PROMISE_BIND_REFINES THEN
  ASM_MESON_TAC[SOURCE_PROMISE_LIFT_REFINES;SOURCE_PROMISE_PROOF_IRREL_RIGHT_REFINES]);;
let SOURCE_PROMISE_CHECKED_FABRICATION = new_definition
 `source_promiseCheckedFabrication mode io wh eq d tm major fab=
   if source_scopeAllowed d fab major then source_promiseBind(io d fab)(\tfab.
    source_promiseBind(eq d tm tfab)(\equal.if equal then source_promiseBind
     (if source_verifiedChecks mode then source_promiseProofIrrel io wh d fab major
      else source_promiseLift(source_cachedPure T))
     (\certified.source_promiseLift(source_cachedPure(if certified then fab else major)))
     else source_promiseLift(source_cachedPure major)))
   else source_promiseLift(source_cachedPure major)`;;
let SOURCE_PROMISE_CHECKED_FABRICATION_REFINES = prove
 (`!mode size sync io wh eq r.
   (!d e.source_promiseRefines size sync(io d e)(\slots.source_cachedCallIO(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)(\slots.source_cachedCallWhnf(r slots)d e)) /\
   (!d a b.source_promiseRefines size sync(eq d a b)(\slots.source_cachedCallDefeq(r slots)d a b)) ==>
   !d tm major fab.source_promiseRefines size sync(source_promiseCheckedFabrication mode io wh eq d tm major fab)
    (\slots.source_cachedCheckedFabrication mode(r slots)d tm major fab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_CHECKED_FABRICATION;SOURCE_CACHED_CHECKED_FABRICATION] THEN
  COND_CASES_TAC THEN REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES] THEN
  MATCH_MP_TAC SOURCE_PROMISE_BIND_REFINES THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  MATCH_MP_TAC SOURCE_PROMISE_BIND_REFINES THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `equal:bool` THEN
  COND_CASES_TAC THEN REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES] THEN
  MATCH_MP_TAC SOURCE_PROMISE_BIND_REFINES THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_CACHED_CERT_AT] THEN COND_CASES_TAC THEN
    ASM_MESON_TAC[SOURCE_PROMISE_PROOF_IRREL_REFINES;SOURCE_PROMISE_LIFT_REFINES];
    REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES]]);;
let SOURCE_PROMISE_MAJOR_AFTER = new_definition
 `source_promiseMajorAfter mode fe size sync actor io wh eq d branch rl cvj cnP tn cvT caps major tm=
   match branch with SourceMajorK ->(match getAppFn tm with EConst tn' us ->
    if tn'=tn /\ LENGTH(cv_lparams cvj)=LENGTH us then
     if cnP<=LENGTH(getAppArgs tm) then source_promiseCheckedFabrication mode io wh eq d tm major
       (mkAppN(EConst(rr_ctor rl)us)(rule_take cnP(getAppArgs tm)))
     else source_promiseLift(source_cachedPure major)
    else source_promiseLift(source_cachedPure major) | _ ->source_promiseLift(source_cachedPure major))
   | SourceMajorEta ->(match getAppFn tm with EConst tn' us ->
    if tn'=tn /\ LENGTH(getAppArgs tm)=caps_etaParams caps /\ LENGTH us=LENGTH(cv_lparams cvT) /\
     source_capsNeverZero(cv_lparams cvT)us caps /\ ~MEM tn source_reservedBasisNames /\
     ~MEM(caps_etaCtor caps)source_reservedBasisNames then
      source_promiseBind(source_promiseProjGuards(source_indices(caps_etaFields caps))fe size sync actor tn
        (\entry.~(entry=NONE)))(\good.if good then
       source_promiseBind(source_promiseLift(source_cachedProjNodes(source_indices(caps_etaFields caps))tn major))
        (\projs.let fab=mkAppN(EConst(caps_etaCtor caps)us)(APPEND(getAppArgs tm)projs)in
         source_promiseLift(source_cachedPure(if source_scopeAllowed d fab major then fab else major)))
       else source_promiseLift(source_cachedPure major))
    else source_promiseLift(source_cachedPure major) | _ ->source_promiseLift(source_cachedPure major))
   | SourceMajorAnd ->(match getAppFn tm with EConst tn' us ->
    if tn'=tn /\ LENGTH(getAppArgs tm)=cnP /\ LENGTH(cv_lparams cvj)=LENGTH us then
     source_promiseBind(source_promiseProjGuards(source_indices 2)fe size sync actor source_andName
       (\entry.match entry with SOME pe ->source_pe_ctor pe=rr_ctor rl /\ source_pe_numparams pe=cnP /\
          source_pe_numfields pe=2 /\ source_entryFireOk pe us | NONE ->F))
      (\good.if good then source_promiseBind(source_promiseLift(source_cachedProjNodes[0;1]tn major))
        (\projs.source_promiseCheckedFabrication mode io wh eq d tm major
         (mkAppN(EConst(rr_ctor rl)us)(APPEND(getAppArgs tm)projs)))
       else source_promiseLift(source_cachedPure major))
    else source_promiseLift(source_cachedPure major) | _ ->source_promiseLift(source_cachedPure major))`;;
let SOURCE_PROMISE_MAJOR_AFTER_REFINES = prove
 (`!mode fe size sync actor io wh eq r.
   (!d e.source_promiseRefines size sync(io d e)(\slots.source_cachedCallIO(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)(\slots.source_cachedCallWhnf(r slots)d e)) /\
   (!d a b.source_promiseRefines size sync(eq d a b)(\slots.source_cachedCallDefeq(r slots)d a b)) ==>
   !d branch rl cvj cnP tn cvT caps major tm.source_promiseRefines size sync
    (source_promiseMajorAfter mode fe size sync actor io wh eq d branch rl cvj cnP tn cvT caps major tm)
    (\slots.source_cachedMajorAfter mode(r slots)(source_promiseIndex fe slots)d branch rl cvj cnP tn cvT caps major tm)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `branch:source_major_branch`(cases "source_major_branch")) THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn tm`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_PROMISE_MAJOR_AFTER;SOURCE_CACHED_MAJOR_AFTER] THEN
  REPEAT(source_refinement_cond_tac THEN ASM_REWRITE_TAC[SOURCE_PROMISE_LIFT_REFINES]) THEN
  REWRITE_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_BIND;SOURCE_PROMISE_LIFT;
    SOURCE_CACHED_PURE;distinctness "sum";injectivity "sum";PAIR_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THEN
  ASM_MESON_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_CHECKED_FABRICATION_REFINES;
    SOURCE_PROMISE_PROJ_GUARDS_REFINES;SOURCE_INDEXED_TOWER_SLOTS;SOURCE_INDEXED_AND_SLOTS;
    SOURCE_FORCE_RUN;SOURCE_FORCE_RUN_APPEND;SOURCE_FORCE_RUN_GOOD;SOURCE_CACHED_BIND;
    SOURCE_BIND_INL;SOURCE_BIND_INR;FST;SND;LET_DEF;LET_END_DEF]);;
let SOURCE_PROMISE_MAJOR_TYPED = new_definition
 `source_promiseMajorTyped mode fe size sync actor io wh eq d branch rl cvj cnP tn cvT caps major=
   source_promiseBind(io d major)(\tm.source_promiseBind(wh d tm)
    (source_promiseMajorAfter mode fe size sync actor io wh eq d branch rl cvj cnP tn cvT caps major))`;;
let SOURCE_PROMISE_MAJOR_TYPED_REFINES = prove
 (`!mode fe size sync actor io wh eq r.
   (!d e.source_promiseRefines size sync(io d e)(\slots.source_cachedCallIO(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)(\slots.source_cachedCallWhnf(r slots)d e)) /\
   (!d a b.source_promiseRefines size sync(eq d a b)(\slots.source_cachedCallDefeq(r slots)d a b)) ==>
   !d branch rl cvj cnP tn cvT caps major.source_promiseRefines size sync
    (source_promiseMajorTyped mode fe size sync actor io wh eq d branch rl cvj cnP tn cvT caps major)
    (\slots.source_cachedMajorTyped mode(r slots)(source_promiseIndex fe slots)d branch rl cvj cnP tn cvT caps major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_MAJOR_TYPED;SOURCE_CACHED_MAJOR_TYPED] THEN
  MATCH_MP_TAC SOURCE_PROMISE_BIND_REFINES THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  MATCH_MP_TAC SOURCE_PROMISE_BIND_REFINES THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_PROMISE_MAJOR_AFTER_REFINES]);;
let SOURCE_PROMISE_MAJOR_TO_CTOR = new_definition
 `source_promiseMajorToCtor mode fe size sync actor io wh eq d(recName:kname)rules major=
   source_promiseBind(source_promiseIsCtor fe size sync actor major)(\isCtor.
    if isCtor then source_promiseLift(source_cachedPure major) else match rules with [rl] ->
     source_promiseBind(source_promiseFindCached fe size sync actor(rr_ctor rl))(\info.
      match info with SOME(CICtor cvj cnP cnF) ->
       (match getAppFn(source_piResult(cv_type cvj))with EConst tn tus ->
        source_promiseBind(source_promiseFindCached fe size sync actor tn)(\tyinfo.
         match tyinfo with SOME(CIIndAll cvT caps) ->
          if rr_k rl then source_promiseMajorTyped mode fe size sync actor io wh eq d SourceMajorK rl cvj cnP tn cvT caps major else
          if rr_eta rl then source_promiseMajorTyped mode fe size sync actor io wh eq d SourceMajorEta rl cvj cnP tn cvT caps major else
          if tn=source_andName then source_promiseMajorTyped mode fe size sync actor io wh eq d SourceMajorAnd rl cvj cnP tn cvT caps major
          else source_promiseLift(source_cachedPure major)
         | _ ->source_promiseLift(source_cachedPure major))
        | _ ->source_promiseLift(source_cachedPure major))
       | _ ->source_promiseLift(source_cachedPure major))
     | _ ->source_promiseLift(source_cachedPure major))`;;
let SOURCE_PROMISE_MAJOR_TO_CTOR_REFINES = prove
 (`!mode fe size sync actor io wh eq r.
   (!d e.source_promiseRefines size sync(io d e)(\slots.source_cachedCallIO(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)(\slots.source_cachedCallWhnf(r slots)d e)) /\
   (!d a b.source_promiseRefines size sync(eq d a b)(\slots.source_cachedCallDefeq(r slots)d a b)) ==>
   !d recName rules major.source_promiseRefines size sync
    (source_promiseMajorToCtor mode fe size sync actor io wh eq d recName rules major)
    (\slots.source_cachedMajorToCtor mode(r slots)(source_promiseIndex fe slots)d recName rules major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_MAJOR_TO_CTOR;SOURCE_PROMISE_BIND;
    SOURCE_PROMISE_LIFT;SOURCE_CACHED_PURE;distinctness "sum";injectivity "sum";PAIR_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THEN
  ASM_MESON_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_IS_CTOR_REFINES;
    SOURCE_PROMISE_FIND_CACHED_REFINES;SOURCE_PROMISE_MAJOR_TYPED_REFINES;
    SOURCE_CACHED_MAJOR_TO_CTOR;SOURCE_FORCE_RUN;SOURCE_FORCE_RUN_APPEND;
    SOURCE_FORCE_RUN_GOOD;SOURCE_CACHED_BIND;SOURCE_BIND_INL;SOURCE_BIND_INR;FST;SND]);;
let SOURCE_PROMISE_PREPARE_MAJOR = new_definition
 `source_promisePrepareMajor mode fe size sync actor io wh eq d recName rules major=
   if source_recRuleK rules then
    source_promiseBind(source_promiseMajorToCtor mode fe size sync actor io wh eq d recName rules major)(\majorK.
     source_promiseBind(source_promiseIsCtor fe size sync actor majorK)(\isCtor.
      if isCtor then source_promiseLitMajor fe size sync actor wh d majorK
       else source_promiseLift(source_cachedPure majorK)))
   else source_promiseBind(if source_isStrLit major then source_promiseLift(source_cachedPure major)
    else source_promiseMajorToCtor mode fe size sync actor io wh eq d recName rules major)(\majorE.
     source_promiseBind(source_promiseIsCtor fe size sync actor majorE)(\isCtor.
      if isCtor then source_promiseLift(source_cachedPure majorE)else
       source_promiseBind(wh d majorE)(\major0.source_promiseBind
        (source_promiseLitMajor fe size sync actor wh d major0)
        (source_promiseMajorToCtor mode fe size sync actor io wh eq d recName rules))))`;;
let SOURCE_PROMISE_PREPARE_MAJOR_REFINES = prove
 (`!mode fe size sync actor io wh eq r.
   (!d e.source_promiseRefines size sync(io d e)(\slots.source_cachedCallIO(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)(\slots.source_cachedCallWhnf(r slots)d e)) /\
   (!d a b.source_promiseRefines size sync(eq d a b)(\slots.source_cachedCallDefeq(r slots)d a b)) ==>
   !d recName rules major.source_promiseRefines size sync
    (source_promisePrepareMajor mode fe size sync actor io wh eq d recName rules major)
    (\slots.source_cachedPrepareMajor mode(r slots)(source_promiseIndex fe slots)d recName rules major)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PROMISE_PREPARE_MAJOR;SOURCE_CACHED_PREPARE_MAJOR] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_BIND;SOURCE_PROMISE_LIFT;
    SOURCE_CACHED_PURE;distinctness "sum";injectivity "sum";PAIR_EQ] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC)) THEN
  ASM_MESON_TAC[SOURCE_PROMISE_REFINES;SOURCE_PROMISE_MAJOR_TO_CTOR_REFINES;
    SOURCE_PROMISE_IS_CTOR_REFINES;SOURCE_PROMISE_LIT_MAJOR_REFINES;
    SOURCE_FORCE_RUN;SOURCE_FORCE_RUN_APPEND;SOURCE_FORCE_RUN_GOOD;
    SOURCE_CACHED_BIND;SOURCE_BIND_INL;SOURCE_BIND_INR;FST;SND]);;
let SOURCE_PROMISE_IOTA_CONCRETE_READS = prove
 (`!mode fe size sync actor io wh infer eq r.
   (!d e.source_promiseRefines size sync(io d e)(\slots.source_cachedCallIO(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)(\slots.source_cachedCallWhnf(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(infer d e)(\slots.source_cachedCallInfer(r slots)d e)) /\
   (!d a b.source_promiseRefines size sync(eq d a b)(\slots.source_cachedCallDefeq(r slots)d a b)) ==>
   !d e.source_promiseRefines size sync
    (source_promiseRunIota fe size sync actor
     (source_promisePrepareMajor mode fe size sync actor io wh eq)
     (source_promiseIotaPrepared mode fe size sync actor infer eq)d e)
    (\slots.source_cachedRunIota mode(r slots)(source_promiseIndex fe slots)d e)`,
  MESON_TAC[SOURCE_PROMISE_RUN_IOTA_REFINES;SOURCE_PROMISE_PREPARE_MAJOR_REFINES;
    SOURCE_PROMISE_IOTA_PREPARED_REFINES]);;
let SOURCE_PROMISE_WHNF_APP_CONCRETE_READS = prove
 (`!mode fe size sync actor io wh infer eq r.
   (!d e.source_promiseRefines size sync(io d e)(\slots.source_cachedCallIO(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(wh d e)(\slots.source_cachedCallWhnf(r slots)d e)) /\
   (!d e.source_promiseRefines size sync(infer d e)(\slots.source_cachedCallInfer(r slots)d e)) /\
   (!d a b.source_promiseRefines size sync(eq d a b)(\slots.source_cachedCallDefeq(r slots)d a b)) ==>
   !args d v.source_promiseRefines size sync
    (source_promiseWhnfApp args fe size sync actor
     (source_promiseRunIota fe size sync actor
      (source_promisePrepareMajor mode fe size sync actor io wh eq)
      (source_promiseIotaPrepared mode fe size sync actor infer eq))d v)
    (\slots.source_cachedWhnfApp args mode(r slots)(source_promiseIndex fe slots)d v)`,
  MESON_TAC[SOURCE_PROMISE_WHNF_APP_REFINES;SOURCE_PROMISE_IOTA_CONCRETE_READS]);;
let source_actual_promise_major_reads_theorems=[
 "SOURCE_PROMISE_IS_CTOR_REFINES",SOURCE_PROMISE_IS_CTOR_REFINES;
 "SOURCE_PROMISE_PROJ_GUARDS_REFINES",SOURCE_PROMISE_PROJ_GUARDS_REFINES;
 "SOURCE_PROMISE_PROOF_TYPE_REFINES",SOURCE_PROMISE_PROOF_TYPE_REFINES;
 "SOURCE_PROMISE_PROOF_IRREL_RIGHT_REFINES",SOURCE_PROMISE_PROOF_IRREL_RIGHT_REFINES;
 "SOURCE_PROMISE_PROOF_IRREL_REFINES",SOURCE_PROMISE_PROOF_IRREL_REFINES;
 "SOURCE_PROMISE_CHECKED_FABRICATION_REFINES",SOURCE_PROMISE_CHECKED_FABRICATION_REFINES;
 "SOURCE_PROMISE_MAJOR_AFTER_REFINES",SOURCE_PROMISE_MAJOR_AFTER_REFINES;
 "SOURCE_PROMISE_MAJOR_TYPED_REFINES",SOURCE_PROMISE_MAJOR_TYPED_REFINES;
 "SOURCE_PROMISE_MAJOR_TO_CTOR_REFINES",SOURCE_PROMISE_MAJOR_TO_CTOR_REFINES;
 "SOURCE_PROMISE_PREPARE_MAJOR_REFINES",SOURCE_PROMISE_PREPARE_MAJOR_REFINES;
 "SOURCE_PROMISE_IOTA_CONCRETE_READS",SOURCE_PROMISE_IOTA_CONCRETE_READS;
 "SOURCE_PROMISE_WHNF_APP_CONCRETE_READS",SOURCE_PROMISE_WHNF_APP_CONCRETE_READS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL PROMISE MAJOR READS VERIFIED] %s\n%!" name)source_actual_promise_major_reads_theorems;;
