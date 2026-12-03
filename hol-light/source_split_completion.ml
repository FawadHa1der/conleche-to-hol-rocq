(* The split halves reconstruct the actual ordinary declaration checker.
   Prefix-view equality is derived from constant/table extension and table
   freshness, rather than postulated as a semantic checking callback. *)
open Con_leche;;
open Source_inference;;
open Source_lambda;;
open Source_declaration_checks;;
open Source_nat_structural;;
open Source_nat_definition_stage;;
open Source_trust_stage;;
open Source_full_dispatch;;
open Source_table_records;;
open Source_split_checks;;
open Source_split_view;;
open Source_split_install;;
let SOURCE_SPLIT_PENDING_PREFIX_CALLS = prove
 (`!r before final new newTables kind cv value pos.
   source_fullTablesWF before /\
   source_fullConsts final=APPEND new(source_fullConsts before) /\
   source_fullTables final=APPEND newTables(source_fullTables before) /\
   ALL(\tbl. source_fullFind before(source_tableStruct tbl)=NONE)newTables /\
   source_splitInstallHeader(source_flattenEnv before)cv=INR T /\
   (kind=SourceSplitThm \/ source_splitInstallValue(source_flattenEnv before)cv value=INR T) /\
   source_splitCheckPending r final
     (SourceSplitPending(SourceSplitGroup kind cv value)pos(LENGTH(source_fullConsts before)))=INR T ==>
   source_checkConstantVal r(source_flattenEnv before)cv=INR T /\
   source_checkValue r(source_flattenEnv before)cv value=INR T /\
   (kind=SourceSplitThm ==> ?st u.
     source_call_infer r(source_flattenEnv before)0(cv_type cv)=INR st /\
     source_ensureSort r(source_flattenEnv before)0 st=INR u /\ uc_equiv u LZero=SOME T)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_splitView final(LENGTH(source_fullConsts before))=before` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPLIT_PREFIX_EXACT];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_SPLIT_CHECKED_CALLS THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `source_splitCheckPending r final
    (SourceSplitPending(SourceSplitGroup kind cv value)pos(LENGTH(source_fullConsts before)))=INR T` THEN
  ASM_REWRITE_TAC[SOURCE_SPLIT_CHECK_PENDING;SOURCE_SPLIT_PENDING_GROUP;SOURCE_SPLIT_PENDING_VIS]);;
let SOURCE_SPLIT_DEFINITION_COMPLETE = prove
 (`!r pins fe cv value hint.
   ~MEM(cv_name cv)source_natOpNames /\ ~MEM(cv_name cv)source_natWfNames /\
   source_splitInstallHeader(source_flattenEnv fe)cv=INR T /\
   source_splitInstallValue(source_flattenEnv fe)cv value=INR T /\
   source_splitCheckGroup r(source_flattenEnv fe)(SourceSplitGroup SourceSplitDefn cv value)=INR T ==>
   source_checkFullDecl r pins fe(DeclDefn cv value hint)=INR(source_fullAddConst(CIDefn cv value hint)fe)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_checkConstantVal r(source_flattenEnv fe)cv=INR T /\
    source_checkValue r(source_flattenEnv fe)cv value=INR T` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPLIT_CHECKED_CALLS];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_CHECK_FULL_DECL;SOURCE_FULL_LIFT;SOURCE_CHECK_DEFN_NATIVE;
    SOURCE_CHECK_DEFN_STRUCTURAL;SOURCE_CHECK_DEFN_VALUE;SOURCE_BIND_INR;SOURCE_CHECK_STRUCTURAL;
    cv_name;env_consts;SOURCE_FLATTEN_ENV;SOURCE_FULL_ADD_CONST;SOURCE_FULL_SET_CONSTS]);;
let SOURCE_SPLIT_OPAQUE_COMPLETE = prove
 (`!r pins fe cv value.
   ~MEM(cv_name cv)source_reduceOpNames /\
   source_splitInstallHeader(source_flattenEnv fe)cv=INR T /\
   source_splitInstallValue(source_flattenEnv fe)cv value=INR T /\
   source_splitCheckGroup r(source_flattenEnv fe)(SourceSplitGroup SourceSplitOpaque cv value)=INR T ==>
   source_checkFullDecl r pins fe(DeclOpaque cv value)=INR(source_fullAddConst(CIAxiom cv)fe)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_checkConstantVal r(source_flattenEnv fe)cv=INR T /\
    source_checkValue r(source_flattenEnv fe)cv value=INR T` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_SPLIT_CHECKED_CALLS];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_CHECK_FULL_DECL;SOURCE_FULL_LIFT;SOURCE_CHECK_OPAQUE_STAGE;
    SOURCE_CHECK_OPAQUE_VALUE;SOURCE_BIND_INR;env_consts;SOURCE_FLATTEN_ENV;
    SOURCE_FULL_ADD_CONST;SOURCE_FULL_SET_CONSTS]);;
let SOURCE_SPLIT_THEOREM_COMPLETE = prove
 (`!r pins fe cv value.
   source_splitInstallHeader(source_flattenEnv fe)cv=INR T /\
   source_splitCheckGroup r(source_flattenEnv fe)(SourceSplitGroup SourceSplitThm cv value)=INR T ==>
   source_checkFullDecl r pins fe(DeclThm cv value)=INR(source_fullAddConst(CIThm cv)fe)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`source_flattenEnv fe`;`SourceSplitThm`;
    `cv:constant_val`;`value:kexpr`]SOURCE_SPLIT_CHECKED_CALLS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];ALL_TAC] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_checkThmVal r(source_flattenEnv fe)cv value=
    INR(MK_env(CONS(CIThm cv)(env_consts(source_flattenEnv fe)))(env_tables(source_flattenEnv fe)))`
    ASSUME_TAC THENL [REWRITE_TAC[SOURCE_CHECK_THEOREM_RUN] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_CHECK_FULL_DECL;SOURCE_FULL_LIFT;SOURCE_BIND_INR;env_consts;
    SOURCE_FLATTEN_ENV;SOURCE_FULL_ADD_CONST;SOURCE_FULL_SET_CONSTS]);;
let source_split_completion_theorems=[
 "SOURCE_SPLIT_PENDING_PREFIX_CALLS",SOURCE_SPLIT_PENDING_PREFIX_CALLS;
 "SOURCE_SPLIT_DEFINITION_COMPLETE",SOURCE_SPLIT_DEFINITION_COMPLETE;
 "SOURCE_SPLIT_OPAQUE_COMPLETE",SOURCE_SPLIT_OPAQUE_COMPLETE;
 "SOURCE_SPLIT_THEOREM_COMPLETE",SOURCE_SPLIT_THEOREM_COMPLETE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SPLIT COMPLETION VERIFIED] %s\n%!" name)source_split_completion_theorems;;
