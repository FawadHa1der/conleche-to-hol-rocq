(* Actual case-3 firing certificate: indexed metadata, cached level
   comparison, nested pins, lazy constructor-type lookup, full telescope
   certificates and canonical-index comparison, in source execution order. *)
open Con_leche;;
open Plain_rule;;
open Level_compare;;
open Source_inference;;
open Source_iota;;
open Source_frame;;
open Source_rule_scope;;
open Source_indexed_env;;
open Source_cached_calls;;
open Source_cached_effect_simulation;;
open Source_cached_constant_reads;;
open Source_cached_constant_effects;;
open Source_cached_comparison_lists;;
open Source_cached_iota_certificates;;
open Source_cached_iota_inputs;;
open Source_fuel_run_composition;;
open Source_success_refinement;;
open Source_knot_fuel_monotone;;
open Source_refinement_iota;;
let SOURCE_INDEXED_IOTA_NEVER_PROP = new_definition
 `source_indexedIotaNeverProp fe cv us <=> match getAppFn(source_piResult(cv_type cv))with
   EConst tn tus->(match source_indexedFind fe tn with
    SOME(CIIndAll it caps)->LENGTH(cv_lparams it)=LENGTH us /\
     source_capsNeverZero(cv_lparams it)us caps | _->F) | _->F`;;
let SOURCE_INDEXED_IOTA_CASE3 = new_definition
 `source_indexedIotaCase3 fe rl cv us <=> ~rr_k rl /\ ~source_indexedIotaNeverProp fe cv us`;;
let SOURCE_CACHED_FIRE_LEVELS = new_definition
 `source_cachedFireLevels rl lps us ctorLps=source_cachedPure
   (match rr_fire rl with FireNested lvls pins->MAP(uc_subst lps us)lvls
    | FirePlain->MAP(\p.uc_subst lps us(LParam p))ctorLps)`;;
let SOURCE_CACHED_FIRE_ARGS = new_definition
 `source_cachedFireArgs rl lps us args rP=match rr_fire rl with
   FireNested lvls pins->source_cachedPinArgs pins lps us(rule_take rP args)(rP-1)
   | FirePlain->source_cachedPure(rule_take(rr_ctorParams rl)args)`;;
let SOURCE_CACHED_FIRE_TYPED = new_definition
 `source_cachedFireTyped r fe d cj usj mI rP cnP margs idx=
   source_cachedBind(source_cachedTypeAt fe cj cj usj)(\ty.
    source_cachedBind(source_cachedIotaCerts margs r d ty [])(\certified.
     if certified then source_cachedIotaIndex r d mI rP cnP ty margs idx
     else source_cachedPure F))`;;
let SOURCE_CACHED_FIRE_CHECK = new_definition
 `source_cachedFireCheck mode r fe d cv mI rP rl cvj cj us usj args margs=
   source_cachedCertAt mode
    (source_cachedBind(source_cachedFireLevels rl(cv_lparams cv)us(cv_lparams cvj))(\cmpLvls.
     if source_indexedIotaCase3 fe rl cvj cmpLvls then
      source_cachedBind(source_cachedEquivList usj cmpLvls)(\levelResult.
       source_cachedBind(source_cachedLiftFueled SourceUniverseMismatch levelResult)(\levelOk.
        if levelOk then
         source_cachedBind(source_cachedFireArgs rl(cv_lparams cv)us args rP)(\cmpArgs.
          source_cachedBind(source_cachedDefeqList(rule_take(rr_ctorParams rl)margs)r d cmpArgs)(\paramsOk.
           if paramsOk then source_cachedFireTyped r fe d cj usj mI rP(rr_ctorParams rl)margs
             (rule_drop rP(rule_take mI args)) else source_cachedPure F))
        else source_cachedPure F))
     else source_cachedPure T))`;;
let SOURCE_INDEXED_IOTA_CASE3_EQ = prove
 (`!fe env rl cv us.(!name.source_indexedFind fe name=Env_find env name) ==>
   (source_indexedIotaCase3 fe rl cv us <=> source_iotaCase3 env rl cv us)`,
  SIMP_TAC[SOURCE_INDEXED_IOTA_CASE3;SOURCE_INDEXED_IOTA_NEVER_PROP;
    SOURCE_IOTA_CASE3;SOURCE_IOTA_CTOR_NEVER_PROP]);;
let SOURCE_CACHED_FIRE_COMPARANDS_EXACT = prove
 (`!rl lps us ctorLps args rP.
   source_cachedFireLevels rl lps us ctorLps=
    source_cachedPure(FST(source_recFireComparands rl lps us ctorLps args rP)) /\
   source_cachedFireArgs rl lps us args rP=
    source_cachedPure(SND(source_recFireComparands rl lps us ctorLps args rP))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_FIRE_LEVELS;SOURCE_CACHED_FIRE_ARGS;
    SOURCE_REC_FIRE_COMPARANDS] THEN
  STRUCT_CASES_TAC(ISPEC `rr_fire rl`(cases "rec_fire")) THEN
  REWRITE_TAC[SOURCE_CACHED_PIN_ARGS_EXACT;FST;SND]);;
let SOURCE_KNOT_IOTA_INDEX_MONOTONE = prove
 (`!mode env d mI rP cnP ty margs idx.source_fuelMonotone
   (\fuel.source_iotaIndexOk(source_pureKnot mode fuel)env d mI rP cnP ty margs idx)`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
  MESON_TAC[SOURCE_IOTA_INDEX_REFINES;SOURCE_KNOT_FUEL_REFINES;SOURCE_RESULT_REFINES]);;
let SOURCE_CACHED_FIRE_TYPED_SIMULATION = prove
 (`!mode env fe r d cj cvj np nf usj mI rP cnP margs idx st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   (!name.source_indexedFind fe name=Env_find env name) /\ source_envScoped env /\
   Env_find env cj=SOME(CICtor cvj np nf) /\
   ALL(source_frame d)margs /\ ALL(source_frame d)idx /\
   source_cachedFireTyped r fe d cj usj mI rP cnP margs idx st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_bind
    (source_iotaCertsFull margs(source_pureKnot mode fuel)env d
     (source_instantiateLevels(cv_lparams cvj)usj(cv_type cvj)))
    (\certified.if certified then source_iotaIndexOk(source_pureKnot mode fuel)env d mI rP cnP
      (source_instantiateLevels(cv_lparams cvj)usj(cv_type cvj))margs idx else INR F))value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_FIRE_TYPED;SOURCE_CACHED_BIND_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?ty afterType certified afterCerts.
   source_cachedTypeAt fe cj cj usj st=INR(ty,afterType) /\
   source_cachedIotaCerts margs r d ty [] afterType=INR(certified,afterCerts) /\
   (if certified then source_cachedIotaIndex r d mI rP cnP ty margs idx afterCerts
    else source_cachedPure F afterCerts)=INR(value,next)`
   (X_CHOOSE_THEN `ty:kexpr`(X_CHOOSE_THEN `afterType:source_cached_state`
    (X_CHOOSE_THEN `certified:bool`(X_CHOOSE_THEN `afterCerts:source_cached_state` STRIP_ASSUME_TAC)))) THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env afterType /\
   ty=source_instantiateLevels(cv_lparams cvj)usj(cv_type cvj)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_TYPE_AT_CORRECT;injectivity "option";toConstantVal];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d ty` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_STORED_TYPE_FRAME;toConstantVal];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env afterCerts /\
   source_fuelRuns(\fuel.source_iotaCertsFull margs(source_pureKnot mode fuel)env d ty)certified`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_IOTA_CERTS_FULL_SIMULATION];ALL_TAC] THEN
  ASM_CASES_TAC `certified:bool` THENL
   [SUBGOAL_THEN `source_cachedOK mode env next /\
     source_fuelRuns(\fuel.source_iotaIndexOk(source_pureKnot mode fuel)env d mI rP cnP ty margs idx)value`
     STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_IOTA_INDEX_SIMULATION];ALL_TAC] THEN
    MP_TAC(ISPECL [`\fuel.source_iotaCertsFull margs(source_pureKnot mode fuel)env d ty`;
     `\fuel.source_iotaIndexOk(source_pureKnot mode fuel)env d mI rP cnP ty margs idx`;
     `T`;`value:bool`]SOURCE_FUEL_RUNS_COMMON) THEN
    ASM_REWRITE_TAC[SOURCE_KNOT_IOTA_CERTS_MONOTONE;SOURCE_KNOT_IOTA_INDEX_MONOTONE] THEN
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN MESON_TAC[SOURCE_BIND_INR];
    RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN ASM_MESON_TAC[SOURCE_FUEL_RUNS;SOURCE_BIND_INR]]);;
let SOURCE_KNOT_FIRE_TYPED_MONOTONE = prove
 (`!mode env d ty margs mI rP cnP idx.source_fuelMonotone
   (\fuel.source_bind(source_iotaCertsFull margs(source_pureKnot mode fuel)env d ty)
    (\ok.if ok then source_iotaIndexOk(source_pureKnot mode fuel)env d mI rP cnP ty margs idx else INR F))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  REWRITE_TAC[SOURCE_KNOT_IOTA_CERTS_MONOTONE] THEN GEN_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[SOURCE_KNOT_IOTA_INDEX_MONOTONE;SOURCE_FUEL_MONOTONE_PURE]);;
let SOURCE_CACHED_FIRE_CHECK_SIMULATION = prove
 (`!mode env fe r d c cv mI rP rules rl cj cvj np nf us usj args margs st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   source_envScoped env /\ source_rulesScoped env /\
   Env_find env c=SOME(CIRec cv mI rP rules) /\ MEM rl rules /\
   Env_find env cj=SOME(CICtor cvj np nf) /\ LENGTH args=mI+1 /\
   ALL(source_frame d)args /\ ALL(source_frame d)margs /\
   source_cachedFireCheck mode r fe d cv mI rP rl cvj cj us usj args margs st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_fireCheck mode(source_pureKnot mode fuel)env d
    cv mI rP rl cvj us usj args margs)value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `cmp=source_recFireComparands rl(cv_lparams cv)us(cv_lparams cvj)args rP` THEN
  SUBGOAL_THEN `ALL(source_frame d)(SND cmp) /\
    ALL(source_frame d)(rule_take(rr_ctorParams rl)margs) /\
    ALL(source_frame d)(rule_drop rP(rule_take mI args))` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "cmp" THEN ASM_MESON_TAC[SOURCE_STORED_COMPARANDS_FRAME;RULE_ALL_TAKE_DROP];ALL_TAC] THEN
  SUBGOAL_THEN `source_indexedIotaCase3 fe rl cvj(FST cmp)=source_iotaCase3 env rl cvj(FST cmp)`
   ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_INDEXED_IOTA_CASE3_EQ];ALL_TAC] THEN
  RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_FIRE_CHECK;SOURCE_CACHED_CERT_AT;
   SOURCE_CACHED_FIRE_COMPARANDS_EXACT;GSYM(ASSUME `cmp=source_recFireComparands rl(cv_lparams cv)us(cv_lparams cvj)args rP`);
   SOURCE_CACHED_BIND;SOURCE_CACHED_PURE;SOURCE_BIND_INR;FST;SND]) THEN
  ASM_CASES_TAC `source_verifiedChecks mode /\ source_iotaCase3 env rl cvj(FST cmp)` THENL
   [ALL_TAC;
    SUBGOAL_THEN `value=T /\ next=st` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SOURCE_CACHED_PURE_RUN;injectivity "sum";PAIR_EQ];ALL_TAC] THEN
    ASM_REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `0` THEN
    ASM_MESON_TAC[SOURCE_FIRE_CHECK_UNCONDITIONAL]] THEN
  SUBGOAL_THEN `?levelResult afterLevels levelOk afterLift.
   source_cachedEquivList usj(FST cmp)st=INR(levelResult,afterLevels) /\
   source_cachedLiftFueled SourceUniverseMismatch levelResult afterLevels=INR(levelOk,afterLift) /\
   (if levelOk then source_cachedBind(source_cachedDefeqList(rule_take(rr_ctorParams rl)margs)r d(SND cmp))
     (\paramsOk.if paramsOk then source_cachedFireTyped r fe d cj usj mI rP(rr_ctorParams rl)margs
       (rule_drop rP(rule_take mI args)) else source_cachedPure F)afterLift
    else source_cachedPure F afterLift)=INR(value,next)`
   (X_CHOOSE_THEN `levelResult:bool option`(X_CHOOSE_THEN `afterLevels:source_cached_state`
    (X_CHOOSE_THEN `levelOk:bool`(X_CHOOSE_THEN `afterLift:source_cached_state` STRIP_ASSUME_TAC)))) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_BIND];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env afterLift /\ afterLift=afterLevels /\
   source_liftFueled SourceUniverseMismatch(uc_equivList usj(FST cmp))=INR levelOk`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_EQUIV_LIST_CORRECT;SOURCE_CACHED_LIFT_FUELED_RUN];ALL_TAC] THEN
  ASM_CASES_TAC `levelOk:bool` THENL
   [ALL_TAC;
    RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `0` THEN
    ASM_REWRITE_TAC[SOURCE_FIRE_CHECK;LET_DEF;LET_END_DEF;GSYM(ASSUME `cmp=source_recFireComparands rl(cv_lparams cv)us(cv_lparams cvj)args rP`);
     SOURCE_BIND_INR] THEN ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN `?paramsOk afterParams.
   source_cachedDefeqList(rule_take(rr_ctorParams rl)margs)r d(SND cmp)afterLift=INR(paramsOk,afterParams) /\
   (if paramsOk then source_cachedFireTyped r fe d cj usj mI rP(rr_ctorParams rl)margs
      (rule_drop rP(rule_take mI args))afterParams else source_cachedPure F afterParams)=INR(value,next)`
   (X_CHOOSE_THEN `paramsOk:bool`(X_CHOOSE_THEN `afterParams:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env afterParams /\
   source_fuelRuns(\fuel.source_defEqList(source_pureKnot mode fuel)env d
    (rule_take(rr_ctorParams rl)margs)(SND cmp))paramsOk` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_DEFEQ_LIST_SIMULATION];ALL_TAC] THEN
  ASM_CASES_TAC `paramsOk:bool` THENL
   [SUBGOAL_THEN `source_cachedOK mode env next /\
     source_fuelRuns(\fuel.source_bind
      (source_iotaCertsFull margs(source_pureKnot mode fuel)env d
       (source_instantiateLevels(cv_lparams cvj)usj(cv_type cvj)))
      (\ok.if ok then source_iotaIndexOk(source_pureKnot mode fuel)env d mI rP(rr_ctorParams rl)
        (source_instantiateLevels(cv_lparams cvj)usj(cv_type cvj))margs(rule_drop rP(rule_take mI args))else INR F))value`
     STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_FIRE_TYPED_SIMULATION];ALL_TAC] THEN
    MP_TAC(ISPECL [`\fuel.source_defEqList(source_pureKnot mode fuel)env d(rule_take(rr_ctorParams rl)margs)(SND cmp)`;
     `\fuel.source_bind(source_iotaCertsFull margs(source_pureKnot mode fuel)env d
        (source_instantiateLevels(cv_lparams cvj)usj(cv_type cvj)))
       (\ok.if ok then source_iotaIndexOk(source_pureKnot mode fuel)env d mI rP(rr_ctorParams rl)
         (source_instantiateLevels(cv_lparams cvj)usj(cv_type cvj))margs(rule_drop rP(rule_take mI args))else INR F)`;
     `T`;`value:bool`]SOURCE_FUEL_RUNS_COMMON) THEN
    ASM_REWRITE_TAC[SOURCE_KNOT_DEFEQ_LIST_MONOTONE;SOURCE_KNOT_FIRE_TYPED_MONOTONE] THEN
    DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN
    ASM_REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `fuel:num` THEN
    ASM_REWRITE_TAC[SOURCE_FIRE_CHECK;LET_DEF;LET_END_DEF;GSYM(ASSUME `cmp=source_recFireComparands rl(cv_lparams cv)us(cv_lparams cvj)args rP`);
      SOURCE_BIND_INR];
    RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN
    UNDISCH_TAC `source_fuelRuns(\fuel.source_defEqList(source_pureKnot mode fuel)env d(rule_take(rr_ctorParams rl)margs)(SND cmp))paramsOk` THEN
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN
    ASM_REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `fuel:num` THEN
    ASM_REWRITE_TAC[SOURCE_FIRE_CHECK;LET_DEF;LET_END_DEF;GSYM(ASSUME `cmp=source_recFireComparands rl(cv_lparams cv)us(cv_lparams cvj)args rP`);
      SOURCE_BIND_INR] THEN ASM_MESON_TAC[]]);;
let source_cached_iota_fire_theorems=[
 "SOURCE_INDEXED_IOTA_CASE3_EQ",SOURCE_INDEXED_IOTA_CASE3_EQ;
 "SOURCE_CACHED_FIRE_COMPARANDS_EXACT",SOURCE_CACHED_FIRE_COMPARANDS_EXACT;
 "SOURCE_KNOT_IOTA_INDEX_MONOTONE",SOURCE_KNOT_IOTA_INDEX_MONOTONE;
 "SOURCE_CACHED_FIRE_TYPED_SIMULATION",SOURCE_CACHED_FIRE_TYPED_SIMULATION;
 "SOURCE_KNOT_FIRE_TYPED_MONOTONE",SOURCE_KNOT_FIRE_TYPED_MONOTONE;
 "SOURCE_CACHED_FIRE_CHECK_SIMULATION",SOURCE_CACHED_FIRE_CHECK_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED IOTA FIRE VERIFIED] %s\n%!" name)source_cached_iota_fire_theorems;;
