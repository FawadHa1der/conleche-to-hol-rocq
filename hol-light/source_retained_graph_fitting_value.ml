(* The installed head applied to its actual fitting source arguments is
   the concrete graph leaf at the declared universe valuation. *)
open Con_leche;;
open Source_syntax;;

open Source_graph_rec_assignment;;
open Source_rec_value_lookup;;
open Source_resolution_reading;;
open Source_declaration_checks;;
open Source_nat_reduction;;
open Spine_model;;
open Source_graph_recursor_value;;
open Source_recursor_value;;
let SOURCE_RETAINED_GRAPH_FITTING_VALUE = prove
 (`!S cval env blocks g rd rows find p j q c fvs major phi rho us d e runtimeVal runtimeEnv.
   let next=runtimeVal in
   let out=runtimeEnv in
   source_retainedNames(source_graphRecReadings S cval env blocks g rd rows)(source_consBlockRecsT find p 0 rows env)runtimeVal runtimeEnv /\
   SetTheory S /\ source_nameNodup(MAP(\q. cv_name(FST q))rows) /\ source_nthOption rows j=SOME q /\
   source_getDefault(source_readClasses rd)j 0=c /\
   source_genMajor g c(LENGTH(source_genPrefix g))=SOME(fvs,major) /\
   getAppFn e=EConst(cv_name(FST q))us /\
   source_spineFit S cval env(Level_substFn phi(cv_lparams(FST q))us)(\i. st_empty S)
    (source_recursorFields g fvs major)(MAP(\a. interp S next out(source_readAt d a)phi rho)(getAppArgs e)) ==>
   interp S next out(source_readAt d e)phi rho=
    source_graphRecursorLeaf S cval env blocks(Level_substFn phi(cv_lparams(FST q))us)(\i. st_empty S)g rd c fvs
      (MAP(\a. interp S next out(source_readAt d a)phi rho)(getAppArgs e))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LET_DEF;LET_END_DEF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_readAt d e=mkAppN(EConst(cv_name(FST(q:constant_val#source_target_major#kexpr list)))us)
    (MAP(source_readAt d)(getAppArgs e))` SUBST1_TAC THENL
   [MP_TAC(AP_TERM `source_readAt d`(SPEC `e:kexpr`MKAPPN_GETAPP)) THEN
    ASM_REWRITE_TAC[SOURCE_READ_MKAPPN;SOURCE_READ_AT;SOURCE_CLOSEN] THEN MESON_TAC[];ALL_TAC] THEN
  REWRITE_TAC[SPINE_INTERP_APPS;GSYM MAP_o;o_DEF] THEN
  SUBGOAL_THEN `source_resolved(source_consBlockRecsT find p 0 rows env)
    (cv_name(FST(q:constant_val#source_target_major#kexpr list)))` ASSUME_TAC THENL
   [MP_TAC(SPECL[`rows:(constant_val#source_target_major#kexpr list)list`;`find:kname->constant_info option`;
      `p:source_block_shape`;`0`;`env:kenv`;`j:num`;`q:constant_val#source_target_major#kexpr list`]SOURCE_RECS_LOOKUP_INDEX) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN(fun th->REWRITE_TAC[SOURCE_RESOLVED;th;distinctness "option"])];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`source_graphRecReadings S cval env blocks g rd rows`;
    `source_consBlockRecsT find p 0 rows env`;`runtimeVal:kname->(kname->num)->V`;`runtimeEnv:kenv`;
    `cv_name(FST(q:constant_val#source_target_major#kexpr list))`;`us:klevel list`;`phi:kname->num`;`rho:num->V`]
    SOURCE_RESOLVED_CONST_READING) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL(fst(strip_forall(concl SOURCE_GRAPH_REC_INSTALLED_CONSTANT)))SOURCE_GRAPH_REC_INSTALLED_CONSTANT) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[SOURCE_GRAPH_RECURSOR_VALUE] THEN
  MATCH_MP_TAC SOURCE_RECURSOR_VALUE_APP THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let source_retained_graph_fitting_value_theorems=["SOURCE_RETAINED_GRAPH_FITTING_VALUE",SOURCE_RETAINED_GRAPH_FITTING_VALUE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RETAINED GRAPH FITTING VALUE VERIFIED] %s\n%!" name)source_retained_graph_fitting_value_theorems;;
