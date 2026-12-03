(* The K.53 syntactic prefix is shared literally by the pure and cached
   paths. Every recorded node is visited before the next field. *)
open Con_leche;;
open Source_actual_cached_target_params;;
open Source_actual_cached_former_batch;;
open Source_cached_calls;;
open Source_cached_install_guards;;
open Source_cached_invariant;;
open Source_fuel_run_composition;;
open Source_class_fields;;
open Source_class_records;;
open Source_target_abs_bindings;;
open Source_target_params;;
open Source_nest_records;;
open Source_nest_syntax;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_declaration_checks;;
open Source_syntax;;
open Source_inference;;
open Source_lambda;;
let SOURCE_TARGET_K53_ARGUMENTS = new_definition
 `source_targetK53Arguments p mc tele majDom f=match source_stripPis(LENGTH tele)f with
   NONE -> NONE | SOME(teleW,leafW) ->
    if ~(MAP source_eraseFVarTys teleW=MAP source_eraseFVarTys tele) then NONE else
    match getAppFn leafW,getAppFn majDom with EConst i' us',EConst i us ->
     if i'=i /\ LENGTH(getAppArgs leafW)=LENGTH(getAppArgs majDom) /\
       MAP source_eraseFVarTys(source_drop(source_majorNumParams mc)(getAppArgs leafW))=
        MAP source_eraseFVarTys(source_drop(source_majorNumParams mc)(getAppArgs majDom)) /\
       source_nestOcc(source_memberNames p)0 0(mkAppN(EConst i' us')
        (source_take(source_majorNumParams mc)(getAppArgs leafW))) then
      SOME(us',source_take(source_majorNumParams mc)(getAppArgs leafW)) else NONE
     | _ -> NONE`;;
let SOURCE_ORIGINAL_TARGET_K53_FACTOR = prove
 (`!r env p tys mc tele majDom f.
   source_targetK53 r env p tys mc tele majDom f=
   (match source_targetK53Arguments p mc tele majDom f with NONE -> INR F
    | SOME(us,ds) -> source_targetClassMatch r env p tys(source_majorOpeners mc)
       (source_majorLevels mc)(source_majorArgs mc)us ds)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TARGET_K53;SOURCE_TARGET_K53_ARGUMENTS] THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `q:kexpr list#kexpr` ASSUME_TAC)
   (ISPEC `source_stripPis(LENGTH(tele:kexpr list))f`(cases "option")) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `q:kexpr list#kexpr` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `teleW:kexpr list`(X_CHOOSE_THEN `leafW:kexpr` SUBST_ALL_TAC)) THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `getAppFn leafW`(cases "kexpr")) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN(REPEAT_TCL CHOOSE_THEN ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `getAppFn majDom`(cases "kexpr")) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN(REPEAT_TCL CHOOSE_THEN ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;
let SOURCE_ACTUAL_CACHED_TARGET_K53 = new_definition
 `source_actualCachedTargetK53 fuel mode fe p tys mc tele majDom f=
   match source_targetK53Arguments p mc tele majDom f with NONE -> source_cachedPure F
    | SOME(us,ds) -> source_actualCachedTargetClassMatch fuel mode fe p tys(source_majorOpeners mc)
       (source_majorLevels mc)(source_majorArgs mc)us ds`;;
let SOURCE_ORIGINAL_TARGET_K53_MONOTONE = prove
 (`!mode env p tys mc tele majDom f.source_fuelMonotone
   (\fuel.source_targetK53(source_pureKnot mode fuel)env p tys mc tele majDom f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ORIGINAL_TARGET_K53_FACTOR] THEN
  STRUCT_CASES_TAC(ISPEC `source_targetK53Arguments p mc tele majDom f`(cases "option")) THEN
  REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE] THEN
  MP_TAC(ISPEC `a:klevel list#kexpr list` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `us:klevel list`(X_CHOOSE_THEN `ds:kexpr list` SUBST_ALL_TAC)) THEN
  REWRITE_TAC[SOURCE_ORIGINAL_TARGET_CLASS_MATCH_MONOTONE]);;
let SOURCE_ACTUAL_CACHED_TARGET_K53_SIMULATION = prove
 (`!fuel mode env fe p tys mc tele majDom f st ok next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   ALL(source_frame 0)tys /\
   ALL(source_frame(LENGTH(source_majorOpeners mc)))(source_majorOpeners mc) /\
   source_cachedOK mode env st /\
   source_actualCachedTargetK53 fuel mode fe p tys mc tele majDom f st=INR(ok,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_targetK53(source_pureKnot mode fuel)env p tys mc tele majDom f)ok`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_ACTUAL_CACHED_TARGET_K53;SOURCE_ORIGINAL_TARGET_K53_FACTOR] THEN
  STRUCT_CASES_TAC(ISPEC `source_targetK53Arguments p mc tele majDom f`(cases "option")) THENL
   [REWRITE_TAC[SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(ISPEC `a:klevel list#kexpr list` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `us:klevel list`(X_CHOOSE_THEN `ds:kexpr list` SUBST_ALL_TAC)) THEN
  REWRITE_TAC[] THEN MESON_TAC[SOURCE_ACTUAL_CACHED_TARGET_CLASS_MATCH_SIMULATION]);;
let SOURCE_MAJOR_GET_DEFAULT_OPENERS_FRAME = prove
 (`!ms i.ALL(\m.ALL(source_frame(LENGTH(source_majorOpeners m)))(source_majorOpeners m))ms ==>
   ALL(source_frame(LENGTH(source_majorOpeners(source_getDefault ms i source_defaultMajor))))
    (source_majorOpeners(source_getDefault ms i source_defaultMajor))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_GET_DEFAULT_PROPERTY THEN
  ASM_REWRITE_TAC[SOURCE_DEFAULT_MAJOR;SOURCE_MAJOROPENERS;ALL]);;
let SOURCE_ACTUAL_CACHED_CLASS_NODES_AGREE = new_recursive_definition list_RECURSION
 `(!fuel mode fe p tys mc tele leaf fvs i.
   source_actualCachedClassNodesAgree [] fuel mode fe p tys mc tele leaf fvs i=source_cachedPure T) /\
  (!e es fuel mode fe p tys mc tele leaf fvs i.
   source_actualCachedClassNodesAgree(CONS e es)fuel mode fe p tys mc tele leaf fvs i=
   source_cachedBind(source_cachedLift(source_unwrap SourceInvalid SourceCtorTelescope(source_nthOption
    (match source_targetPiDomsWith fvs(source_nfType e) with SOME xs -> xs | NONE -> [])i)))(\f.
   source_cachedBind(source_actualCachedTargetK53 fuel mode fe p tys mc tele leaf f)(\ok.
   source_cachedBind(source_cachedLift(source_guard ok SourceInvalid SourceNonValidOccurrence))(\unused.
    source_actualCachedClassNodesAgree es fuel mode fe p tys mc tele leaf fvs i))))`;;
let SOURCE_ORIGINAL_CLASS_NODES_MONOTONE = prove
 (`!es mode env p tys mc tele leaf fvs i.source_fuelMonotone
   (\fuel.source_classNodesAgree(source_pureKnot mode fuel)env p tys mc tele leaf fvs i es)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_NODES_AGREE;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CLASS_NODES_AGREE] THEN source_actual_constant_fuel_bind_tac THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN REWRITE_TAC[SOURCE_ORIGINAL_TARGET_K53_MONOTONE] THEN
  GEN_TAC THEN source_actual_constant_fuel_bind_tac THEN ASM_REWRITE_TAC[]);;
let SOURCE_ACTUAL_CACHED_CLASS_NODES_SIMULATION = prove
 (`!es fuel mode env fe p tys mc tele leaf fvs i st unit next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   ALL(source_frame 0)tys /\
   ALL(source_frame(LENGTH(source_majorOpeners mc)))(source_majorOpeners mc) /\
   source_cachedOK mode env st /\
   source_actualCachedClassNodesAgree es fuel mode fe p tys mc tele leaf fvs i st=INR(unit,next) ==>
   unit=T /\ source_cachedOK mode env next /\
   source_fuelRuns(\f.source_classNodesAgree(source_pureKnot mode f)env p tys mc tele leaf fvs i es)T`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_CLASS_NODES_AGREE;SOURCE_CACHED_PURE_RUN;
     SOURCE_CLASS_NODES_AGREE;SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?f middle.
   source_nthOption(match source_targetPiDomsWith fvs(source_nfType h) with SOME xs -> xs | NONE -> [])i=SOME f /\
   source_actualCachedTargetK53 fuel mode fe p tys mc tele leaf f st=INR(T,middle) /\
   source_actualCachedClassNodesAgree t fuel mode fe p tys mc tele leaf fvs i middle=INR(unit,next)`
   (X_CHOOSE_THEN `f:kexpr`(X_CHOOSE_THEN `middle:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CLASS_NODES_AGREE;SOURCE_CACHED_BIND_RUN;
     SOURCE_CACHED_LIFT_RUN;SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\
   source_fuelRuns(\fuel.source_targetK53(source_pureKnot mode fuel)env p tys mc tele leaf f)T`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_TARGET_K53_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `unit=T /\ source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_classNodesAgree(source_pureKnot mode fuel)env p tys mc tele leaf fvs i t)T`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?fuel.source_targetK53(source_pureKnot mode fuel)env p tys mc tele leaf f=INR T /\
   source_classNodesAgree(source_pureKnot mode fuel)env p tys mc tele leaf fvs i t=INR T` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
    ASM_REWRITE_TAC[SOURCE_ORIGINAL_TARGET_K53_MONOTONE;SOURCE_ORIGINAL_CLASS_NODES_MONOTONE];
    ASM_REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CLASS_NODES_AGREE;SOURCE_BIND_SUCCESS;
     SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN] THEN MESON_TAC[]]);;
let SOURCE_ACTUAL_CACHED_CLASS_FIELDS_AGREE = new_recursive_definition list_RECURSION
 `(!fuel mode fe p tys ms fvs es i.
   source_actualCachedClassFieldsAgree [] fuel mode fe p tys ms fvs es i=source_cachedPure T) /\
  (!k ks fuel mode fe p tys ms fvs es i.
   source_actualCachedClassFieldsAgree(CONS k ks)fuel mode fe p tys ms fvs es i=
   match k with SourceFieldOrdinary -> source_actualCachedClassFieldsAgree ks fuel mode fe p tys ms fvs es(SUC i)
   | SourceFieldRecursive t tele ->
    source_cachedBind(source_cachedLift(source_unwrap SourceInternal SourceCtorTelescope
     (source_stripPis tele(source_fvarTypeD(source_getDefault fvs i(EBVar 0))))))(\q.
    source_cachedBind(source_cachedLift(source_guard
     (source_classLeafAt(source_getDefault ms t source_defaultMajor)(SND q))SourceInvalid SourceNonValidOccurrence))(\unused.
    source_cachedBind(source_actualCachedClassNodesAgree es fuel mode fe p tys
     (source_getDefault ms t source_defaultMajor)(FST q)(SND q)fvs i)(\unused.
     source_actualCachedClassFieldsAgree ks fuel mode fe p tys ms fvs es(SUC i)))))`;;
let SOURCE_ORIGINAL_CLASS_FIELDS_MONOTONE = prove
 (`!ks mode env p tys ms fvs es i.source_fuelMonotone
   (\fuel.source_classFieldsAgree(source_pureKnot mode fuel)env p tys ms fvs es i ks)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_FIELDS_AGREE;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `h:source_class_field`(cases "source_class_field")) THEN
  ASM_REWRITE_TAC[SOURCE_CLASS_FIELDS_AGREE] THEN
  source_actual_constant_fuel_bind_tac THEN source_actual_constant_fuel_bind_tac THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  ASM_REWRITE_TAC[SOURCE_ORIGINAL_CLASS_NODES_MONOTONE]);;
let SOURCE_ACTUAL_CACHED_CLASS_FIELDS_SIMULATION = prove
 (`!ks fuel mode env fe p tys ms fvs es i st unit next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   ALL(source_frame 0)tys /\
   ALL(\m.ALL(source_frame(LENGTH(source_majorOpeners m)))(source_majorOpeners m))ms /\
   source_cachedOK mode env st /\
   source_actualCachedClassFieldsAgree ks fuel mode fe p tys ms fvs es i st=INR(unit,next) ==>
   unit=T /\ source_cachedOK mode env next /\
   source_fuelRuns(\f.source_classFieldsAgree(source_pureKnot mode f)env p tys ms fvs es i ks)T`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_CLASS_FIELDS_AGREE;SOURCE_CACHED_PURE_RUN;
     SOURCE_CLASS_FIELDS_AGREE;SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC
   (X_CHOOSE_THEN `target:num`(X_CHOOSE_THEN `arity:num` SUBST_ALL_TAC))
   (ISPEC `h:source_class_field`(cases "source_class_field")) THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_CLASS_FIELDS_AGREE;SOURCE_CLASS_FIELDS_AGREE] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `?q middle unused.
   source_stripPis arity(source_fvarTypeD(source_getDefault fvs i(EBVar 0)))=SOME q /\
   source_classLeafAt(source_getDefault ms target source_defaultMajor)(SND q) /\
   source_actualCachedClassNodesAgree es fuel mode fe p tys(source_getDefault ms target source_defaultMajor)
    (FST q)(SND q)fvs i st=INR(unused,middle) /\
   source_actualCachedClassFieldsAgree t fuel mode fe p tys ms fvs es(SUC i)middle=INR(unit,next)`
   (X_CHOOSE_THEN `q:kexpr list#kexpr`(X_CHOOSE_THEN `middle:source_cached_state`
    (X_CHOOSE_THEN `unused:bool` STRIP_ASSUME_TAC))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CLASS_FIELDS_AGREE;SOURCE_CACHED_BIND_RUN;
     SOURCE_CACHED_LIFT_RUN;SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_frame(LENGTH(source_majorOpeners(source_getDefault ms target source_defaultMajor))))
   (source_majorOpeners(source_getDefault ms target source_defaultMajor))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_MAJOR_GET_DEFAULT_OPENERS_FRAME];ALL_TAC] THEN
  SUBGOAL_THEN `unused=T /\ source_cachedOK mode env middle /\
   source_fuelRuns(\f.source_classNodesAgree(source_pureKnot mode f)env p tys
    (source_getDefault ms target source_defaultMajor)(FST q)(SND q)fvs i es)T`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CLASS_NODES_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `unit=T /\ source_cachedOK mode env next /\
   source_fuelRuns(\f.source_classFieldsAgree(source_pureKnot mode f)env p tys ms fvs es(SUC i)t)T`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?f.source_classNodesAgree(source_pureKnot mode f)env p tys
    (source_getDefault ms target source_defaultMajor)(FST q)(SND q)fvs i es=INR T /\
   source_classFieldsAgree(source_pureKnot mode f)env p tys ms fvs es(SUC i)t=INR T` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
    ASM_REWRITE_TAC[SOURCE_ORIGINAL_CLASS_NODES_MONOTONE;SOURCE_ORIGINAL_CLASS_FIELDS_MONOTONE];
    ASM_REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CLASS_FIELDS_AGREE;SOURCE_BIND_SUCCESS;
     SOURCE_UNWRAP_RUN;SOURCE_GUARD_RUN] THEN MESON_TAC[]]);;
let source_actual_cached_class_fields_theorems=[
 "SOURCE_ORIGINAL_TARGET_K53_FACTOR",SOURCE_ORIGINAL_TARGET_K53_FACTOR;
 "SOURCE_ORIGINAL_TARGET_K53_MONOTONE",SOURCE_ORIGINAL_TARGET_K53_MONOTONE;
 "SOURCE_ACTUAL_CACHED_TARGET_K53_SIMULATION",SOURCE_ACTUAL_CACHED_TARGET_K53_SIMULATION;
 "SOURCE_MAJOR_GET_DEFAULT_OPENERS_FRAME",SOURCE_MAJOR_GET_DEFAULT_OPENERS_FRAME;
 "SOURCE_ORIGINAL_CLASS_NODES_MONOTONE",SOURCE_ORIGINAL_CLASS_NODES_MONOTONE;
 "SOURCE_ACTUAL_CACHED_CLASS_NODES_SIMULATION",SOURCE_ACTUAL_CACHED_CLASS_NODES_SIMULATION;
 "SOURCE_ORIGINAL_CLASS_FIELDS_MONOTONE",SOURCE_ORIGINAL_CLASS_FIELDS_MONOTONE;
 "SOURCE_ACTUAL_CACHED_CLASS_FIELDS_SIMULATION",SOURCE_ACTUAL_CACHED_CLASS_FIELDS_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED CLASS FIELDS VERIFIED] %s\n%!" name)source_actual_cached_class_fields_theorems;;
