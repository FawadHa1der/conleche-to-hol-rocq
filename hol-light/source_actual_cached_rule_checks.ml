(* Generated rules retain both indexed resolution environments and the
   literal entry/exit flush around each RHS inference. List order and the
   source's truncated zip behavior are preserved. *)
open Con_leche;;
open Source_actual_cached_rule_infer;;
open Source_actual_cached_former_batch;;
open Source_cached_calls;;
open Source_cached_install_guards;;
open Source_cached_invariant;;
open Source_cached_memo_lanes;;
open Source_cached_resolution_walk;;
open Source_fuel_run_composition;;
open Source_knot_fuel_monotone;;
open Source_rec_rulecheck;;
open Source_class_records;;
open Source_class_generate;;
open Source_block_telescope;;
open Source_declaration_checks;;
open Source_defeq_body;;
open Source_constants;;
open Source_inference;;
open Source_lambda;;
let SOURCE_ACTUAL_CACHED_CLASS_RULE_OK = new_definition
 `source_actualCachedClassRuleOk fuel mode exclusive key feT feR cv n gen=
   source_cachedBind(source_cachedLift(source_guard(source_bvarBound gen=0 /\ ~source_hasFvar gen)
    SourceInternal SourceLooseVariable))(\unused.
   source_cachedBind(source_cachedLift(source_guard(source_exprParams(cv_lparams cv)gen)
    SourceInternal SourceUndeclaredLevel))(\unused.
   source_cachedBind(source_cachedLift(source_guard(source_cachedConstsResolve exclusive key feR gen)
    (if source_mentionsConst source_sorryAxName gen then SourceUnsupported else SourceInvalid)SourceUnresolvedConstant))(\unused.
   source_cachedBind(source_actualCachedRuleInfer fuel mode feR 0 gen)(\unused.
   source_cachedBind(source_cachedLift(source_unwrap SourceInternal SourceCtorTelescope(source_stripLams n gen)))(\q.
   source_cachedBind(source_cachedLift(source_guard(ALL(source_cachedConstsResolve exclusive key feT)(FST q))
    (if source_mentionsConst source_sorryAxName gen then SourceUnsupported else SourceInvalid)SourceUnresolvedConstant))(\unused.
    source_cachedPure gen))))))`;;
let SOURCE_ACTUAL_CACHED_CLASS_RULES_OK = new_recursive_definition list_RECURSION
 `(!fuel mode exclusive key feT feR g recOf cv c.
    source_actualCachedClassRulesOk [] fuel mode exclusive key feT feR g recOf cv c=source_cachedPure []) /\
  (!x xs fuel mode exclusive key feT feR g recOf cv c.
   source_actualCachedClassRulesOk(CONS x xs)fuel mode exclusive key feT feR g recOf cv c=
   source_cachedBind(source_cachedLift(source_unwrap SourceInvalid SourceMissingContainer
    (source_classGenRule g recOf(MAP LParam(cv_lparams cv))c x)))(\gen.
   source_cachedBind(source_actualCachedClassRuleOk fuel mode exclusive key feT feR cv
    (source_genNumParams g+LENGTH(source_genSlots g)+source_ctorNumFields x)gen)(\rule.
   source_cachedBind(source_actualCachedClassRulesOk xs fuel mode exclusive key feT feR g recOf cv c)(\rules.
    source_cachedPure(CONS rule rules)))))`;;
let SOURCE_ACTUAL_CACHED_CLASS_RECS_RULES_OK = new_recursive_definition list_RECURSION
 `(!fuel mode exclusive key feT feR g recOf cs.
   source_actualCachedClassRecsRulesOk [] fuel mode exclusive key feT feR g recOf cs=source_cachedPure []) /\
  (!cv cvs fuel mode exclusive key feT feR g recOf cs.
   source_actualCachedClassRecsRulesOk(CONS cv cvs)fuel mode exclusive key feT feR g recOf cs=
   match cs with [] -> source_cachedPure [] | CONS c rest ->
    source_cachedBind(source_actualCachedClassRulesOk(source_getDefault(source_genCtors g)c [])
     fuel mode exclusive key feT feR g recOf cv c)(\rhss.
    source_cachedBind(source_actualCachedClassRecsRulesOk cvs fuel mode exclusive key feT feR g recOf rest)(\xs.
     source_cachedPure(CONS(cv,source_getDefault(source_genClasses g)c source_defaultMajor,rhss)xs))))`;;
let SOURCE_ACTUAL_CACHED_CLASS_RULE_RUN = prove
 (`!fuel mode exclusive key feT feR cv n gen st out next.
   source_actualCachedClassRuleOk fuel mode exclusive key feT feR cv n gen st=INR(out,next) <=>
   out=gen /\ source_bvarBound gen=0 /\ ~source_hasFvar gen /\
   source_exprParams(cv_lparams cv)gen /\ source_cachedConstsResolve exclusive key feR gen /\
   ?ty ds body.source_actualCachedRuleInfer fuel mode feR 0 gen st=INR(ty,next) /\
    source_stripLams n gen=SOME(ds,body) /\ ALL(source_cachedConstsResolve exclusive key feT)ds`,
  REWRITE_TAC[SOURCE_ACTUAL_CACHED_CLASS_RULE_OK;SOURCE_CACHED_BIND_RUN;
   SOURCE_CACHED_LIFT_RUN;SOURCE_GUARD_RUN;SOURCE_UNWRAP_RUN;SOURCE_CACHED_PURE_RUN;
   EXISTS_PAIR_THM;FST;SND] THEN MESON_TAC[]);;
let SOURCE_ORIGINAL_CLASS_RULE_MONOTONE = prove
 (`!mode envT envR cv n gen.source_fuelMonotone
   (\f.source_classRuleOk(source_pureKnot mode f)envT envR cv n gen)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_FUEL_MONOTONE;SOURCE_CLASS_RULE_RUN] THEN
  MESON_TAC[REWRITE_RULE[SOURCE_CACHED_UNARY_PURE]
    (SPEC `SourceMemoInfer` SOURCE_KNOT_UNARY_FUEL_MONO)]);;
let SOURCE_ACTUAL_CACHED_CLASS_RULE_SIMULATION = prove
 (`!fuel mode exclusive key envT envR feT feR cv n gen st out next.
   source_envScoped envR /\ source_rulesScoped envR /\ source_ruleRhsScoped envR /\ source_projectionScoped envR /\
   (!name.source_indexedFind feT name=Env_find envT name) /\
   (!name.source_indexedFind feR name=Env_find envR name) /\
   (!name field.source_indexedFindProj feR name field=Env_findProj envR name field) /\
   source_cachedResidue st /\
   source_actualCachedClassRuleOk fuel mode exclusive key feT feR cv n gen st=INR(out,next) ==>
   out=gen /\ source_closedWithParams(cv_lparams cv)out /\ source_cachedResidue next /\
   (!nextEnv.source_cachedOK mode nextEnv next) /\
   source_fuelRuns(\f.source_classRuleOk(source_pureKnot mode f)envT envR cv n gen)out`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_CLASS_RULE_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame 0 gen` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLOSED_FRAME;SOURCE_HAS_FVAR];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedResidue next /\ (!nextEnv.source_cachedOK mode nextEnv next) /\
   source_fuelRuns(\f.source_call_infer(source_pureKnot mode f)envR 0 gen)ty`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_RULE_INFER_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_constsResolve envR gen /\ ALL(source_constsResolve envT)ds`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_CONSTS_RESOLVE_REFINEMENT;ALL_MEM];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_CLOSED_WITH_PARAMS] THEN
  ASM_MESON_TAC[SOURCE_HAS_FVAR;SOURCE_FUEL_RUNS;SOURCE_CLASS_RULE_RUN]);;
let SOURCE_ORIGINAL_CLASS_RULES_MONOTONE = prove
 (`!xs mode envT envR g recOf cv c.source_fuelMonotone
   (\f.source_classRulesOk(source_pureKnot mode f)envT envR g recOf cv c xs)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_RULES_OK;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CLASS_RULES_OK] THEN source_actual_constant_fuel_bind_tac THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN REWRITE_TAC[SOURCE_ORIGINAL_CLASS_RULE_MONOTONE] THEN
  GEN_TAC THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN ASM_REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE]);;
let SOURCE_ACTUAL_CACHED_CLASS_RULES_SIMULATION = prove
 (`!xs fuel mode exclusive key envT envR feT feR g recOf cv c st out next.
   source_envScoped envR /\ source_rulesScoped envR /\ source_ruleRhsScoped envR /\ source_projectionScoped envR /\
   (!name.source_indexedFind feT name=Env_find envT name) /\
   (!name.source_indexedFind feR name=Env_find envR name) /\
   (!name field.source_indexedFindProj feR name field=Env_findProj envR name field) /\
   (!entryEnv.source_cachedOK mode entryEnv st) /\
   source_actualCachedClassRulesOk xs fuel mode exclusive key feT feR g recOf cv c st=INR(out,next) ==>
   (!nextEnv.source_cachedOK mode nextEnv next) /\
   source_fuelRuns(\f.source_classRulesOk(source_pureKnot mode f)envT envR g recOf cv c xs)out`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_CLASS_RULES_OK;SOURCE_CACHED_PURE_RUN;
     SOURCE_CLASS_RULES_OK;SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?gen rule middle rules.
   source_classGenRule g recOf(MAP LParam(cv_lparams cv))c h=SOME gen /\
   source_actualCachedClassRuleOk fuel mode exclusive key feT feR cv
    (source_genNumParams g+LENGTH(source_genSlots g)+source_ctorNumFields h)gen st=INR(rule,middle) /\
   source_actualCachedClassRulesOk t fuel mode exclusive key feT feR g recOf cv c middle=INR(rules,next) /\
   out=CONS rule rules`
   (X_CHOOSE_THEN `gen:kexpr`(X_CHOOSE_THEN `rule:kexpr`
    (X_CHOOSE_THEN `middle:source_cached_state`(X_CHOOSE_THEN `rules:kexpr list` STRIP_ASSUME_TAC)))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CLASS_RULES_OK;SOURCE_CACHED_BIND_RUN;
     SOURCE_CACHED_LIFT_RUN;SOURCE_UNWRAP_RUN;SOURCE_CACHED_PURE_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `(!middleEnv.source_cachedOK mode middleEnv middle) /\
   source_fuelRuns(\f.source_classRuleOk(source_pureKnot mode f)envT envR cv
    (source_genNumParams g+LENGTH(source_genSlots g)+source_ctorNumFields h)gen)rule`
   STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CLASS_RULE_SIMULATION;SOURCE_CACHED_OK_RESIDUE];ALL_TAC] THEN
  SUBGOAL_THEN `(!nextEnv.source_cachedOK mode nextEnv next) /\
   source_fuelRuns(\f.source_classRulesOk(source_pureKnot mode f)envT envR g recOf cv c t)rules`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?f.source_classRuleOk(source_pureKnot mode f)envT envR cv
    (source_genNumParams g+LENGTH(source_genSlots g)+source_ctorNumFields h)gen=INR rule /\
   source_classRulesOk(source_pureKnot mode f)envT envR g recOf cv c t=INR rules` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
    ASM_REWRITE_TAC[SOURCE_ORIGINAL_CLASS_RULE_MONOTONE;SOURCE_ORIGINAL_CLASS_RULES_MONOTONE];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CLASS_RULES_OK;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN] THEN
    ASM_MESON_TAC[]]);;
let SOURCE_ORIGINAL_CLASS_RECS_RULES_MONOTONE = prove
 (`!cvs mode envT envR g recOf cs.source_fuelMonotone
   (\f.source_classRecsRulesOk(source_pureKnot mode f)envT envR g recOf cvs cs)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_RECS_RULES_OK;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `cs:num list`(cases "list")) THEN
  REWRITE_TAC[SOURCE_CLASS_RECS_RULES_OK;SOURCE_FUEL_MONOTONE_PURE] THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN REWRITE_TAC[SOURCE_ORIGINAL_CLASS_RULES_MONOTONE] THEN
  GEN_TAC THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN ASM_REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE]);;
let SOURCE_ACTUAL_CACHED_CLASS_RECS_RULES_SIMULATION = prove
 (`!cvs fuel mode exclusive key envT envR feT feR g recOf cs st out next.
   source_envScoped envR /\ source_rulesScoped envR /\ source_ruleRhsScoped envR /\ source_projectionScoped envR /\
   (!name.source_indexedFind feT name=Env_find envT name) /\
   (!name.source_indexedFind feR name=Env_find envR name) /\
   (!name field.source_indexedFindProj feR name field=Env_findProj envR name field) /\
   (!entryEnv.source_cachedOK mode entryEnv st) /\
   source_actualCachedClassRecsRulesOk cvs fuel mode exclusive key feT feR g recOf cs st=INR(out,next) ==>
   (!nextEnv.source_cachedOK mode nextEnv next) /\
   source_fuelRuns(\f.source_classRecsRulesOk(source_pureKnot mode f)envT envR g recOf cvs cs)out`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_CLASS_RECS_RULES_OK;SOURCE_CACHED_PURE_RUN;
     SOURCE_CLASS_RECS_RULES_OK;SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `cs:num list`(cases "list")) THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_CLASS_RECS_RULES_OK;SOURCE_CACHED_PURE_RUN;
     SOURCE_CLASS_RECS_RULES_OK;SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[];ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?rhss middle rest.
   source_actualCachedClassRulesOk(source_getDefault(source_genCtors g)h' [])
    fuel mode exclusive key feT feR g recOf h h' st=INR(rhss,middle) /\
   source_actualCachedClassRecsRulesOk t fuel mode exclusive key feT feR g recOf t' middle=INR(rest,next) /\
   out=CONS(h,source_getDefault(source_genClasses g)h' source_defaultMajor,rhss)rest`
   (X_CHOOSE_THEN `rhss:kexpr list`(X_CHOOSE_THEN `middle:source_cached_state`
    (X_CHOOSE_THEN `rest:(constant_val#source_target_major#kexpr list)list` STRIP_ASSUME_TAC))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CLASS_RECS_RULES_OK;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `(!middleEnv.source_cachedOK mode middleEnv middle) /\
   source_fuelRuns(\f.source_classRulesOk(source_pureKnot mode f)envT envR g recOf h h'
    (source_getDefault(source_genCtors g)h' []))rhss`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CLASS_RULES_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `(!nextEnv.source_cachedOK mode nextEnv next) /\
   source_fuelRuns(\f.source_classRecsRulesOk(source_pureKnot mode f)envT envR g recOf t t')rest`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?f.source_classRulesOk(source_pureKnot mode f)envT envR g recOf h h'
    (source_getDefault(source_genCtors g)h' [])=INR rhss /\
   source_classRecsRulesOk(source_pureKnot mode f)envT envR g recOf t t'=INR rest` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
    ASM_REWRITE_TAC[SOURCE_ORIGINAL_CLASS_RULES_MONOTONE;SOURCE_ORIGINAL_CLASS_RECS_RULES_MONOTONE];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CLASS_RECS_RULES_OK;SOURCE_BIND_SUCCESS] THEN ASM_MESON_TAC[]]);;
let source_actual_cached_rule_checks_theorems=[
 "SOURCE_ACTUAL_CACHED_CLASS_RULE_RUN",SOURCE_ACTUAL_CACHED_CLASS_RULE_RUN;
 "SOURCE_ORIGINAL_CLASS_RULE_MONOTONE",SOURCE_ORIGINAL_CLASS_RULE_MONOTONE;
 "SOURCE_ACTUAL_CACHED_CLASS_RULE_SIMULATION",SOURCE_ACTUAL_CACHED_CLASS_RULE_SIMULATION;
 "SOURCE_ORIGINAL_CLASS_RULES_MONOTONE",SOURCE_ORIGINAL_CLASS_RULES_MONOTONE;
 "SOURCE_ACTUAL_CACHED_CLASS_RULES_SIMULATION",SOURCE_ACTUAL_CACHED_CLASS_RULES_SIMULATION;
 "SOURCE_ORIGINAL_CLASS_RECS_RULES_MONOTONE",SOURCE_ORIGINAL_CLASS_RECS_RULES_MONOTONE;
 "SOURCE_ACTUAL_CACHED_CLASS_RECS_RULES_SIMULATION",SOURCE_ACTUAL_CACHED_CLASS_RECS_RULES_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED RULE CHECKS VERIFIED] %s\n%!" name)source_actual_cached_rule_checks_theorems;;
