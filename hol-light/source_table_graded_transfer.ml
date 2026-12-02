(* Projection-table growth preserves existing graded expressions. The
   constant store fixes interpretation, while grading additionally needs
   every previously available projection to remain available. *)
open Con_leche;;
open Spine_model;;
open Recursor_transfer;;
open Source_table_records;;
open Source_table_field_laws;;
let SOURCE_INTERP_SAME_CONSTANTS = prove
 (`!e S cval env out phi rho. env_consts out=env_consts env ==>
   interp S cval out e phi rho=interp S cval env e phi rho`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[interp;ENV_FIND]);;
let SOURCE_LITERAL_SAME_CONSTANTS = prove
 (`!lit env out. env_consts out=env_consts env ==>
   (WellDenoted_lit out lit <=> WellDenoted_lit env lit)`,
  MATCH_MP_TAC literal_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[WellDenoted_lit;natLit_wf;strLit_wf;ENV_FIND]);;
let SOURCE_TABLE_FIND_SAME_CONSTANTS = prove
 (`!env out n. env_consts out=env_consts env ==>
   Env_find out n=Env_find env n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[ENV_FIND]);;
let SOURCE_GRADED_TABLE_GROWTH = prove
 (`!e S cval env out phi rho.
   env_consts out=env_consts env /\
   (!tn i. (?entry. Env_findProj env tn i=SOME entry) ==>
            ?entry. Env_findProj out tn i=SOME entry) /\
   GradedDenoted S cval env e phi rho ==>
   GradedDenoted S cval out e phi rho`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SPEC_TAC(`rho:num->V`,`rho:num->V`) THEN
  SPEC_TAC(`phi:kname->num`,`phi:kname->num`) THEN
  SPEC_TAC(`e:kexpr`,`e:kexpr`) THEN
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[GradedDenoted] THEN
  ASM_SIMP_TAC[SOURCE_INTERP_SAME_CONSTANTS;SOURCE_LITERAL_SAME_CONSTANTS;
    SOURCE_TABLE_FIND_SAME_CONSTANTS] THEN
  REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;
let SOURCE_GRADED_TRANSFER_TABLE_GROWTH = prove
 (`!S cval env out.
   env_consts out=env_consts env /\
   (!tn i. (?entry. Env_findProj env tn i=SOME entry) ==>
            ?entry. Env_findProj out tn i=SOME entry) ==>
   GradedTransfer S cval env cval out`,
  REWRITE_TAC[GradedTransfer] THEN
  MESON_TAC[SOURCE_GRADED_TABLE_GROWTH;SOURCE_INTERP_SAME_CONSTANTS]);;
let SOURCE_FULL_ADD_TABLE_GRADED_TRANSFER = prove
 (`!S cval fe tbl.
   GradedTransfer S cval(source_flattenEnv fe)cval
    (source_flattenEnv(source_fullAddTable tbl fe))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SOURCE_GRADED_TRANSFER_TABLE_GROWTH THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_FLATTEN_ENV;SOURCE_FULL_ADD_TABLE;SOURCE_FULL_CONSTS;env_consts];
    MAP_EVERY X_GEN_TAC[`tn:kname`;`i:num`] THEN
    REWRITE_TAC[SOURCE_FULL_ADD_TABLE_FIELD_LOOKUP] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;
let source_table_graded_transfer_theorems=[
 "SOURCE_INTERP_SAME_CONSTANTS",SOURCE_INTERP_SAME_CONSTANTS;
 "SOURCE_LITERAL_SAME_CONSTANTS",SOURCE_LITERAL_SAME_CONSTANTS;
 "SOURCE_TABLE_FIND_SAME_CONSTANTS",SOURCE_TABLE_FIND_SAME_CONSTANTS;
 "SOURCE_GRADED_TABLE_GROWTH",SOURCE_GRADED_TABLE_GROWTH;
 "SOURCE_GRADED_TRANSFER_TABLE_GROWTH",SOURCE_GRADED_TRANSFER_TABLE_GROWTH;
 "SOURCE_FULL_ADD_TABLE_GRADED_TRANSFER",SOURCE_FULL_ADD_TABLE_GRADED_TRANSFER];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE TABLE GRADED TRANSFER VERIFIED] %s\n%!" name)source_table_graded_transfer_theorems;;
