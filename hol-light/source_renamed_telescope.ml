(* Renaming preserves the actual telescope operations, including the
   instantiations used to read recorded constructor field domains. *)
open Con_leche;;
open Source_free_renaming;;
open Source_class_generate;;
let SOURCE_RENAME_FREE_MK_PIS = prove
 (`!ds f body. source_renameFree f(source_mkPis ds body)=
   source_mkPis(MAP(source_renameFree f)ds)(source_renameFree f body)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[SOURCE_MK_PIS;MAP;SOURCE_RENAME_FREE_CLAUSES]);;
let SOURCE_RENAME_FREE_DOMAINS = prove
 (`!xs e ds f. source_targetPiDomsWith xs e=SOME ds ==>
   source_targetPiDomsWith(MAP(source_renameFree f)xs)(source_renameFree f e)=SOME(MAP(source_renameFree f)ds)`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_TARGET_PI_DOMS_WITH;injectivity "option";MAP] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[MAP];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_TARGET_PI_DOMS_WITH;distinctness "option";SOURCE_OPTION_MAP_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `rest:kexpr list` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[MAP;SOURCE_RENAME_FREE_CLAUSES;SOURCE_TARGET_PI_DOMS_WITH;GSYM SOURCE_RENAME_FREE_INST] THEN
  SUBGOAL_THEN `source_targetPiDomsWith(MAP(source_renameFree f)t)(source_renameFree f(source_inst1 h 0 a1))=
   SOME(MAP(source_renameFree f)rest)` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];REWRITE_TAC[SOURCE_OPTION_MAP]]);;
let SOURCE_OPEN_PIS_DOMAINS = prove
 (`!n e d fvs body. source_openPisAtFvars n e d=SOME(fvs,body) ==>
   source_targetPiDomsWith fvs e=SOME(MAP source_fvarTypeD fvs)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_OPEN_PIS_FVARS;injectivity "option";PAIR_EQ] THEN
    MESON_TAC[SOURCE_TARGET_PI_DOMS_WITH;MAP];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_OPEN_PIS_SUC_RUN] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:kexpr`(X_CHOOSE_THEN `B:kexpr`(X_CHOOSE_THEN `more:kexpr list` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[SOURCE_TARGET_PI_DOMS_WITH;MAP;SOURCE_FVAR_TYPE] THEN
  SUBGOAL_THEN `source_targetPiDomsWith more(source_inst1(EFVar d A)0 B)=SOME(MAP source_fvarTypeD more)` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN MAP_EVERY EXISTS_TAC[`SUC d`;`body:kexpr`] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SOURCE_OPTION_MAP]]);;
let source_renamed_telescope_theorems=[
 "SOURCE_RENAME_FREE_MK_PIS",SOURCE_RENAME_FREE_MK_PIS;
 "SOURCE_RENAME_FREE_DOMAINS",SOURCE_RENAME_FREE_DOMAINS;
 "SOURCE_OPEN_PIS_DOMAINS",SOURCE_OPEN_PIS_DOMAINS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE RENAMED TELESCOPE VERIFIED] %s\n%!" name)source_renamed_telescope_theorems;;
