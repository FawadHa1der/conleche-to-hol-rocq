(* The actual temporary and final recursor stores have identical reading views. *)
open Con_leche;;
open Source_reading_view;;
open Source_bare_class_model;;
open Source_rec_store;;
let SOURCE_READING_VIEW_REFL = prove
 (`!env. source_readingView env env`,REWRITE_TAC[SOURCE_READING_VIEW]);;
let SOURCE_READING_VIEW_CONS = prove
 (`!env env' ci ci'. source_readingView env env' /\ ci_name ci=ci_name ci' /\
   cv_lparams(toConstantVal ci)=cv_lparams(toConstantVal ci') ==>
   source_readingView(MK_env(CONS ci(env_consts env))(env_tables env))
     (MK_env(CONS ci'(env_consts env'))(env_tables env'))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_READING_VIEW] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[env_tables] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ENV_FIND;env_consts;find_const] THEN
  ASM_CASES_TAC `ci_name ci'=c` THEN ASM_REWRITE_TAC[injectivity "option"] THEN
  ASM_REWRITE_TAC[GSYM ENV_FIND] THEN ASM_MESON_TAC[]);;
let SOURCE_RECS_BARE_FINAL_VIEW = prove
 (`!rows bare env env' find p i.
   MAP FST(bare:(constant_val#num)list)=MAP FST(rows:(constant_val#source_target_major#kexpr list)list) /\
   source_readingView env env' ==>
   source_readingView(source_consBlockRecsBare p i bare env)(source_consBlockRecsT find p i rows env')`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `bare:(constant_val#num)list`(cases "list")) THEN
  REWRITE_TAC[MAP;distinctness "list";injectivity "list";SOURCE_CONS_BLOCK_RECS_BARE;SOURCE_CONS_BLOCK_RECS_T] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_READING_VIEW_CONS THEN ASM_REWRITE_TAC[ci_name;toConstantVal]);;
let SOURCE_CLASS_FER_FINAL_VIEW = prove
 (`!rows gens classes ms env find p.
   MAP FST(rows:(constant_val#source_target_major#kexpr list)list)=gens /\
   LENGTH(gens:constant_val list)=LENGTH(classes:num list) ==>
   source_readingView(source_classFeR p ms gens classes env)(source_consBlockRecsT find p 0 rows env)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_CLASS_FER] THEN
  MATCH_MP_TAC SOURCE_RECS_BARE_FINAL_VIEW THEN ASM_REWRITE_TAC[SOURCE_READING_VIEW_REFL] THEN
  MATCH_MP_TAC SOURCE_CLASS_FER_DECLARATIONS THEN ASM_REWRITE_TAC[]);;
let source_rec_store_view_theorems=[
 "SOURCE_READING_VIEW_REFL",SOURCE_READING_VIEW_REFL;
 "SOURCE_READING_VIEW_CONS",SOURCE_READING_VIEW_CONS;
 "SOURCE_RECS_BARE_FINAL_VIEW",SOURCE_RECS_BARE_FINAL_VIEW;
 "SOURCE_CLASS_FER_FINAL_VIEW",SOURCE_CLASS_FER_FINAL_VIEW];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE REC STORE VIEW VERIFIED] %s\n%!" name)source_rec_store_view_theorems;;
