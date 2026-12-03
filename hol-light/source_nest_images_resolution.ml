(* Root and ancestor restoration images retain exactly the names present
   in their checked context and saved stack keys. *)
open Con_leche;;
open Source_nest_context;;
open Source_nest_records;;
open Source_resolution_crest;;
open Source_resolution_syntax;;
open Source_declaration_checks;;
open Source_table_scope;;
open Source_bulk_syntax;;
let SOURCE_ROOT_HOLE_IMAGES_RESOLVED = prove
 (`!ctx env. ALL(source_resolved env)(source_ctxNames ctx) /\
   ALL(source_constsResolve env)(source_ctxParams ctx) ==>
   !i v. source_nestHoleImg ctx[]i=SOME v ==> source_constsResolve env v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_NEST_HOLE_IMG] THEN COND_CASES_TAC THEN
  REWRITE_TAC[distinctness "option";injectivity "option"] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN `i-source_ctxNumParams ctx<LENGTH(source_ctxNames ctx)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`i:num`;`source_ctxNumParams ctx`;`LENGTH(source_ctxNames ctx)`]SOURCE_BULK_SUB_LT) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    MP_TAC(ASSUME `source_ctxNumParams ctx<=i /\ i<source_hiAt ctx 0`) THEN
    REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES] THEN MESON_TAC[];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_RESOLVE_APPS THEN REWRITE_TAC[SOURCE_CONSTS_RESOLVE] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_GET_DEFAULT_ALL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;
let SOURCE_NEST_HOLE_IMAGES_RESOLVED = prove
 (`!prog ctx env. ALL(source_resolved env)(source_ctxNames ctx) /\
   ALL(source_constsResolve env)(source_ctxParams ctx) /\
   ALL(\h. source_resolved env(source_keyName(source_holeKey h)) /\
    ALL(source_constsResolve env)(source_keyArgs(source_holeKey h)))prog ==>
   !i v. source_nestHoleImg ctx prog i=SOME v ==> source_constsResolve env v`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ALL] THEN MESON_TAC[SOURCE_ROOT_HOLE_IMAGES_RESOLVED];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i v. source_nestHoleImg ctx t i=SOME v ==> source_constsResolve env v` ASSUME_TAC THENL
   [MP_TAC(SPECL[`ctx:source_nest_ctx`;`env:kenv`](ASSUME
     `!ctx env. ALL(source_resolved env)(source_ctxNames ctx) /\
      ALL(source_constsResolve env)(source_ctxParams ctx) /\
      ALL(\h. source_resolved env(source_keyName(source_holeKey h)) /\
       ALL(source_constsResolve env)(source_keyArgs(source_holeKey h)))t ==>
      !i v. source_nestHoleImg ctx t i=SOME v ==> source_constsResolve env v`)) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_HOLE_IMG] THEN COND_CASES_TAC THENL
   [REWRITE_TAC[injectivity "option"] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    MATCH_MP_TAC SOURCE_RESOLVE_APPS THEN ASM_REWRITE_TAC[SOURCE_CONSTS_RESOLVE;ALL_MAP;o_DEF] THEN
    UNDISCH_TAC `ALL(source_constsResolve env)(source_keyArgs(source_holeKey h))` THEN
    MATCH_MP_TAC MONO_ALL THEN X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN
    BETA_TAC THEN MATCH_MP_TAC SOURCE_REPLACE_FVARS_RESOLVES THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC THEN MP_TAC(SPECL[`i:num`;`v:kexpr`](ASSUME
      `!i v. source_nestHoleImg ctx t i=SOME v ==> source_constsResolve env v`)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;DISCH_THEN ACCEPT_TAC]]);;
let source_nest_images_resolution_theorems=[
 "SOURCE_ROOT_HOLE_IMAGES_RESOLVED",SOURCE_ROOT_HOLE_IMAGES_RESOLVED;
 "SOURCE_NEST_HOLE_IMAGES_RESOLVED",SOURCE_NEST_HOLE_IMAGES_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NEST IMAGES RESOLUTION VERIFIED] %s\n%!" name)source_nest_images_resolution_theorems;;
