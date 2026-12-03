(* The generated constructor record is assembled from the actual datum,
   minor slot, opened fields, checked node agreement and declared type. *)
open Con_leche;;
open Source_actual_cached_class_fields;;
open Source_actual_cached_former_batch;;
open Source_cached_calls;;
open Source_cached_install_guards;;
open Source_cached_invariant;;
open Source_fuel_run_composition;;
open Source_class_fields;;
open Source_class_records;;
open Source_class_generate;;
open Source_target_major;;
open Source_target_params;;
open Source_nest_records;;
open Source_nest_syntax;;
open Source_nest_context;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_declaration_checks;;
open Source_syntax;;
open Source_inference;;
open Source_lambda;;
let SOURCE_ACTUAL_CACHED_CLASS_CTOR_OF = new_definition
 `source_actualCachedClassCtorOf fuel mode fe p tys rd ms c ca=
   let es=FILTER(\e.source_nfCtor e=cv_name(FST ca))(source_majorNfs(source_getDefault ms c source_defaultMajor)) in
   source_cachedBind(source_cachedLift(source_unwrap SourceInternal SourceCtorTelescope(source_nthOption es 0)))(\e0.
   source_cachedBind(source_cachedLift(source_classMinorSlot rd c(cv_name(FST ca))))(\q.
   source_cachedBind(source_cachedLift(source_unwrap SourceInternal SourceCtorTelescope
    (source_openPisAtFvars(SND ca)(source_nfType e0)(source_bs_nP p+source_blockK p))))(\oq.
   source_cachedBind(source_cachedLift(source_classFieldsOf p(SND q)0(FST oq)))(\ks.
   source_cachedBind(source_actualCachedClassFieldsAgree ks fuel mode fe p tys ms(FST oq)es 0)(\unused.
   let m=source_getDefault ms c source_defaultMajor in
   source_cachedBind(source_cachedLift(source_unwrap SourceInternal SourceContainerParameters
    (source_instPisWith(source_majorArgs m)(source_targetCtorAt m(FST ca)))))(\tyd.
    source_cachedPure(SourceClassCtor(FST ca)(SND ca)ks tyd(source_nfType e0))))))))`;;
let SOURCE_ORIGINAL_CLASS_CTOR_MONOTONE = prove
 (`!mode env p tys rd ms c ca.source_fuelMonotone
   (\fuel.source_classCtorOf(source_pureKnot mode fuel)env p tys rd ms c ca)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CLASS_CTOR_OF;LET_DEF;LET_END_DEF] THEN
  source_actual_constant_fuel_bind_tac THEN source_actual_constant_fuel_bind_tac THEN
  source_actual_constant_fuel_bind_tac THEN source_actual_constant_fuel_bind_tac THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN REWRITE_TAC[SOURCE_ORIGINAL_CLASS_FIELDS_MONOTONE] THEN
  GEN_TAC THEN source_actual_constant_fuel_bind_tac THEN REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE]);;
let SOURCE_ACTUAL_CACHED_CLASS_CTOR_SIMULATION = prove
 (`!fuel mode env fe p tys rd ms c ca st out next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   ALL(source_frame 0)tys /\
   ALL(\m.ALL(source_frame(LENGTH(source_majorOpeners m)))(source_majorOpeners m))ms /\
   source_cachedOK mode env st /\
   source_actualCachedClassCtorOf fuel mode fe p tys rd ms c ca st=INR(out,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\f.source_classCtorOf(source_pureKnot mode f)env p tys rd ms c ca)out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?e0 q oq ks tyd unused.
   source_nthOption(FILTER(\e.source_nfCtor e=cv_name(FST ca))
    (source_majorNfs(source_getDefault ms c source_defaultMajor)))0=SOME e0 /\
   source_classMinorSlot rd c(cv_name(FST ca))=INR q /\
   source_openPisAtFvars(SND ca)(source_nfType e0)(source_bs_nP p+source_blockK p)=SOME oq /\
   source_classFieldsOf p(SND q)0(FST oq)=INR ks /\
   source_actualCachedClassFieldsAgree ks fuel mode fe p tys ms(FST oq)
    (FILTER(\e.source_nfCtor e=cv_name(FST ca))(source_majorNfs(source_getDefault ms c source_defaultMajor)))0 st=INR(unused,next) /\
   source_instPisWith(source_majorArgs(source_getDefault ms c source_defaultMajor))
    (source_targetCtorAt(source_getDefault ms c source_defaultMajor)(FST ca))=SOME tyd /\
   out=SourceClassCtor(FST ca)(SND ca)ks tyd(source_nfType e0)`
   (X_CHOOSE_THEN `e0:source_nest_ctor_nf`(X_CHOOSE_THEN `q:num#(num#num)list`
    (X_CHOOSE_THEN `oq:kexpr list#kexpr`(X_CHOOSE_THEN `ks:source_class_field list`
     (X_CHOOSE_THEN `tyd:kexpr`(X_CHOOSE_THEN `unused:bool` STRIP_ASSUME_TAC)))))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CLASS_CTOR_OF;LET_DEF;LET_END_DEF;
     SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_LIFT_RUN;SOURCE_CACHED_PURE_RUN;SOURCE_UNWRAP_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `unused=T /\ source_cachedOK mode env next /\
   source_fuelRuns(\f.source_classFieldsAgree(source_pureKnot mode f)env p tys ms(FST oq)
    (FILTER(\e.source_nfCtor e=cv_name(FST ca))(source_majorNfs(source_getDefault ms c source_defaultMajor)))0 ks)T`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CLASS_FIELDS_SIMULATION];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SOURCE_FUEL_RUNS;SOURCE_CLASS_CTOR_OF;LET_DEF;LET_END_DEF;
   SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN]);;
let SOURCE_ACTUAL_CACHED_CLASS_CTORS_OF = new_recursive_definition list_RECURSION
 `(!fuel mode fe p tys rd ms c.
   source_actualCachedClassCtorsOf [] fuel mode fe p tys rd ms c=source_cachedPure []) /\
  (!ca cs fuel mode fe p tys rd ms c.
   source_actualCachedClassCtorsOf(CONS ca cs)fuel mode fe p tys rd ms c=
   source_cachedBind(source_actualCachedClassCtorOf fuel mode fe p tys rd ms c ca)(\x.
   source_cachedBind(source_actualCachedClassCtorsOf cs fuel mode fe p tys rd ms c)
    (\xs.source_cachedPure(CONS x xs))))`;;
let SOURCE_ORIGINAL_CLASS_CTORS_MONOTONE = prove
 (`!cs mode env p tys rd ms c.source_fuelMonotone
   (\fuel.source_classCtorsOf(source_pureKnot mode fuel)env p tys rd ms c cs)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_CTORS_OF;SOURCE_RESULT_MAP_M;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_FUEL_MONOTONE;SOURCE_CLASS_CTORS_OF;SOURCE_RESULT_MAP_M;SOURCE_BIND_SUCCESS] THEN
  REPEAT STRIP_TAC THEN
  ASM_MESON_TAC[SOURCE_FUEL_MONOTONE;SOURCE_ORIGINAL_CLASS_CTOR_MONOTONE;SOURCE_CLASS_CTORS_OF]);;
let SOURCE_ACTUAL_CACHED_CLASS_CTORS_SIMULATION = prove
 (`!cs fuel mode env fe p tys rd ms c st out next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   ALL(source_frame 0)tys /\
   ALL(\m.ALL(source_frame(LENGTH(source_majorOpeners m)))(source_majorOpeners m))ms /\
   source_cachedOK mode env st /\
   source_actualCachedClassCtorsOf cs fuel mode fe p tys rd ms c st=INR(out,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\f.source_classCtorsOf(source_pureKnot mode f)env p tys rd ms c cs)out`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_CLASS_CTORS_OF;SOURCE_CACHED_PURE_RUN;
     SOURCE_CLASS_CTORS_OF;SOURCE_RESULT_MAP_M;SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?x middle xs.source_actualCachedClassCtorOf fuel mode fe p tys rd ms c h st=INR(x,middle) /\
   source_actualCachedClassCtorsOf t fuel mode fe p tys rd ms c middle=INR(xs,next) /\ out=CONS x xs`
   (X_CHOOSE_THEN `x:source_class_ctor`(X_CHOOSE_THEN `middle:source_cached_state`
    (X_CHOOSE_THEN `xs:source_class_ctor list` STRIP_ASSUME_TAC))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CLASS_CTORS_OF;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\
   source_fuelRuns(\f.source_classCtorOf(source_pureKnot mode f)env p tys rd ms c h)x`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CLASS_CTOR_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
   source_fuelRuns(\f.source_classCtorsOf(source_pureKnot mode f)env p tys rd ms c t)xs`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?f.source_classCtorOf(source_pureKnot mode f)env p tys rd ms c h=INR x /\
   source_classCtorsOf(source_pureKnot mode f)env p tys rd ms c t=INR xs` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
    ASM_REWRITE_TAC[SOURCE_ORIGINAL_CLASS_CTOR_MONOTONE;SOURCE_ORIGINAL_CLASS_CTORS_MONOTONE];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CLASS_CTORS_OF;SOURCE_RESULT_MAP_M;SOURCE_BIND_SUCCESS] THEN MESON_TAC[]]);;
let SOURCE_ACTUAL_CACHED_CLASSES_CTORS = new_recursive_definition list_RECURSION
 `(!fuel mode fe p tys rd ms c.
   source_actualCachedClassesCtors [] fuel mode fe p tys rd ms c=source_cachedPure []) /\
  (!m targets fuel mode fe p tys rd ms c.
   source_actualCachedClassesCtors(CONS m targets)fuel mode fe p tys rd ms c=
   source_cachedBind(source_actualCachedClassCtorsOf(source_majorCtors m)fuel mode fe p tys rd ms c)(\xs.
   source_cachedBind(source_actualCachedClassesCtors targets fuel mode fe p tys rd ms(SUC c))
    (\xss.source_cachedPure(CONS xs xss))))`;;
let SOURCE_ORIGINAL_CLASSES_CTORS_MONOTONE = prove
 (`!targets mode env p tys rd ms c.source_fuelMonotone
   (\fuel.source_classesCtors(source_pureKnot mode fuel)env p tys rd ms c targets)`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[SOURCE_CLASSES_CTORS;SOURCE_FUEL_MONOTONE_PURE];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CLASSES_CTORS] THEN MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN
  REWRITE_TAC[SOURCE_ORIGINAL_CLASS_CTORS_MONOTONE] THEN GEN_TAC THEN
  MATCH_MP_TAC SOURCE_FUEL_MONOTONE_BIND THEN ASM_REWRITE_TAC[SOURCE_FUEL_MONOTONE_PURE]);;
let SOURCE_ACTUAL_CACHED_CLASSES_CTORS_SIMULATION = prove
 (`!targets fuel mode env fe p tys rd ms c st out next.
   source_envScoped env /\ source_rulesScoped env /\ source_ruleRhsScoped env /\ source_projectionScoped env /\
   (!name.source_indexedFind fe name=Env_find env name) /\
   (!name field.source_indexedFindProj fe name field=Env_findProj env name field) /\
   ALL(source_frame 0)tys /\
   ALL(\m.ALL(source_frame(LENGTH(source_majorOpeners m)))(source_majorOpeners m))ms /\
   source_cachedOK mode env st /\
   source_actualCachedClassesCtors targets fuel mode fe p tys rd ms c st=INR(out,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\f.source_classesCtors(source_pureKnot mode f)env p tys rd ms c targets)out`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_ACTUAL_CACHED_CLASSES_CTORS;SOURCE_CACHED_PURE_RUN;
     SOURCE_CLASSES_CTORS;SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?xs middle xss.
   source_actualCachedClassCtorsOf(source_majorCtors h)fuel mode fe p tys rd ms c st=INR(xs,middle) /\
   source_actualCachedClassesCtors t fuel mode fe p tys rd ms(SUC c)middle=INR(xss,next) /\ out=CONS xs xss`
   (X_CHOOSE_THEN `xs:source_class_ctor list`(X_CHOOSE_THEN `middle:source_cached_state`
    (X_CHOOSE_THEN `xss:(source_class_ctor list)list` STRIP_ASSUME_TAC))) THENL
   [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CLASSES_CTORS;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env middle /\
   source_fuelRuns(\f.source_classCtorsOf(source_pureKnot mode f)env p tys rd ms c(source_majorCtors h))xs`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_ACTUAL_CACHED_CLASS_CTORS_SIMULATION];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
   source_fuelRuns(\f.source_classesCtors(source_pureKnot mode f)env p tys rd ms(SUC c)t)xss`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?f.source_classCtorsOf(source_pureKnot mode f)env p tys rd ms c(source_majorCtors h)=INR xs /\
   source_classesCtors(source_pureKnot mode f)env p tys rd ms(SUC c)t=INR xss` MP_TAC THENL
   [MATCH_MP_TAC SOURCE_FUEL_RUNS_COMMON THEN
    ASM_REWRITE_TAC[SOURCE_ORIGINAL_CLASS_CTORS_MONOTONE;SOURCE_ORIGINAL_CLASSES_CTORS_MONOTONE];
    REWRITE_TAC[SOURCE_FUEL_RUNS;SOURCE_CLASSES_CTORS;SOURCE_BIND_SUCCESS] THEN MESON_TAC[]]);;
let source_actual_cached_class_ctors_theorems=[
 "SOURCE_ORIGINAL_CLASS_CTOR_MONOTONE",SOURCE_ORIGINAL_CLASS_CTOR_MONOTONE;
 "SOURCE_ACTUAL_CACHED_CLASS_CTOR_SIMULATION",SOURCE_ACTUAL_CACHED_CLASS_CTOR_SIMULATION;
 "SOURCE_ORIGINAL_CLASS_CTORS_MONOTONE",SOURCE_ORIGINAL_CLASS_CTORS_MONOTONE;
 "SOURCE_ACTUAL_CACHED_CLASS_CTORS_SIMULATION",SOURCE_ACTUAL_CACHED_CLASS_CTORS_SIMULATION;
 "SOURCE_ORIGINAL_CLASSES_CTORS_MONOTONE",SOURCE_ORIGINAL_CLASSES_CTORS_MONOTONE;
 "SOURCE_ACTUAL_CACHED_CLASSES_CTORS_SIMULATION",SOURCE_ACTUAL_CACHED_CLASSES_CTORS_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ACTUAL CACHED CLASS CTORS VERIFIED] %s\n%!" name)source_actual_cached_class_ctors_theorems;;
