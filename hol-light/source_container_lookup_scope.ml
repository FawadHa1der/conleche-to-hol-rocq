(* Every constructor read while expanding a mutual container comes from
   the actual stored signature map, including the source's filtered entries. *)
open Con_leche;;
open Source_container_signature_closure;;
let SOURCE_NEST_CONTAINER_TARGET = prove
 (`!ctx env name. source_ctxFind ctx=Env_find env ==>
   source_nestContainer ctx name=source_targetCtorsOf env name`,
  SIMP_TAC[SOURCE_TARGET_CTORS_OF;SOURCE_NEST_CONTAINER;SOURCE_CTXFIND]);;
let SOURCE_NEST_CONTAINER_TYPES_SCOPED = prove
 (`!ctx env name np cs. source_ctxFind ctx=Env_find env /\ source_envScoped env /\
   source_nestContainer ctx name=SOME(np,cs) ==>
   ALL(\ca. source_fvarRange(cv_type(FST ca))=0 /\ source_bvarBound(cv_type(FST ca))=0)cs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_targetCtorsOf env name=SOME(np,cs)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_CONTAINER_TARGET];ALL_TAC] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `ca:constant_val#num` THEN DISCH_TAC THEN
  MP_TAC(SPECL[`env:kenv`;`name:kname`;`np:num`;`cs:(constant_val#num)list`;`ca:constant_val#num`]SOURCE_TARGET_CONTAINER_ENTRIES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `c:kname`(X_CHOOSE_THEN `ci:constant_info`
    (X_CHOOSE_THEN `entry:constant_val#num#num` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `FST(ca:constant_val#num)=toConstantVal ci` SUBST1_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_CTOR_ENTRY_VALUE];ALL_TAC] THEN
  ASM_MESON_TAC[SOURCE_SCOPE_DECLARATION;SOURCE_CLOSED_WITH_PARAMS]);;
let SOURCE_NEST_GROUP_TYPES_SCOPED = prove
 (`!names ctx env np cs. source_ctxFind ctx=Env_find env /\ source_envScoped env /\
   source_nestGroupCtors ctx np names=INR cs ==>
   ALL(\ca. source_fvarRange(cv_type(FST ca))=0 /\ source_bvarBound(cv_type(FST ca))=0)cs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_GROUP_CTORS;injectivity "sum"] THEN MESON_TAC[ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_GROUP_CTORS;SOURCE_BIND_SUCCESS;SOURCE_UNWRAP_RUN;injectivity "sum"] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ALL(\ca. source_fvarRange(cv_type(FST ca))=0 /\ source_bvarBound(cv_type(FST ca))=0)
    (SND(x:num#(constant_val#num)list))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_CONTAINER_TYPES_SCOPED THEN
    MAP_EVERY EXISTS_TAC[`ctx:source_nest_ctx`;`env:kenv`;`h:kname`;`FST(x:num#(constant_val#num)list)`] THEN
    ASM_REWRITE_TAC[PAIR];ALL_TAC] THEN
  ASM_MESON_TAC[ALL_APPEND]);;
let source_container_lookup_scope_theorems=[
 "SOURCE_NEST_CONTAINER_TARGET",SOURCE_NEST_CONTAINER_TARGET;
 "SOURCE_NEST_CONTAINER_TYPES_SCOPED",SOURCE_NEST_CONTAINER_TYPES_SCOPED;
 "SOURCE_NEST_GROUP_TYPES_SCOPED",SOURCE_NEST_GROUP_TYPES_SCOPED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CONTAINER LOOKUP SCOPE VERIFIED] %s\n%!" name)source_container_lookup_scope_theorems;;
