(* Exact source canonical replacement preserves raw name support, including
   annotations. The instantiation and replacement images are checked syntax. *)
open Con_leche;;
open Source_resolution_record;;
let SOURCE_INST_PIS_RESOLVES = prove
 (`!args e support tail. ALL(source_constsResolve support)args /\ source_constsResolve support e /\
   source_instPisWith args e=SOME tail ==> source_constsResolve support tail`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_INST_PIS_WITH;injectivity "option";ALL] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_INST_PIS_WITH;distinctness "option";ALL;SOURCE_CONSTS_RESOLVE] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`source_inst1 h 0 a1`;`support:kenv`;`tail:kexpr`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC SOURCE_RESOLVE_INSTANTIATE THEN ASM_REWRITE_TAC[]);;
let SOURCE_APP_HOLE_RESOLVES = prove
 (`!support f b n e h. (!c us v. f c us=SOME v ==> source_constsResolve support v) /\
   source_appHole f b n e=SOME h ==> source_constsResolve support h`,
  MESON_TAC[SOURCE_APP_HOLE_ORIGIN]);;
let SOURCE_REPLACE_APPS_RESOLVES = prove
 (`!e support f b n. (!c us v. f c us=SOME v ==> source_constsResolve support v) /\ source_constsResolve support e ==>
   source_constsResolve support(source_replaceApps f b n e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_CONSTS_RESOLVE] THEN REPEAT STRIP_TAC THEN
  TRY(fun ((_,w)as g) ->
    if can(find_term(fun t -> type_of t= `:kexpr option`))w then failwith "option branch" else ASM_MESON_TAC[] g) THENL
   [DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `h:kexpr` ASSUME_TAC)(ISPEC `source_appHole f b n(EConst a0 a1)`(cases "option")) THEN
    ASM_REWRITE_TAC[SOURCE_CONSTS_RESOLVE] THEN ASM_MESON_TAC[SOURCE_APP_HOLE_RESOLVES];
    DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `h:kexpr` ASSUME_TAC)(ISPEC `source_appHole f b n(EApp a0 a1)`(cases "option")) THEN
    ASM_REWRITE_TAC[SOURCE_CONSTS_RESOLVE] THEN ASM_MESON_TAC[SOURCE_APP_HOLE_RESOLVES]]);;
let SOURCE_REPLACE_FVARS_RESOLVES = prove
 (`!e support f. (!i v. f i=SOME v ==> source_constsResolve support v) /\ source_constsResolve support e ==>
   source_constsResolve support(source_replaceFVars f e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_CONSTS_RESOLVE] THEN REPEAT STRIP_TAC THEN
  TRY(fun ((_,w)as g) ->
    if can(find_term(fun t -> type_of t= `:kexpr option`))w then failwith "option branch" else ASM_MESON_TAC[] g) THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `v:kexpr` ASSUME_TAC)(ISPEC `(f:num->kexpr option)a0`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_CONSTS_RESOLVE] THEN ASM_MESON_TAC[]);;
let SOURCE_CANON_SUB_RESOLVES = prove
 (`!support names us n c vs h. source_nestCanonSub names us n c vs=SOME h ==> source_constsResolve support h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CANON_SUB] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[distinctness "option";SOURCE_OPTION_MAP_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[SOURCE_CONSTS_RESOLVE]);;
let SOURCE_PHS_RESOLVES = prove
 (`!support n. ALL(source_constsResolve support)(source_nestPhs n)`,
  REWRITE_TAC[SOURCE_NEST_PHS;ALL_MAP;o_DEF;SOURCE_CONSTS_RESOLVE;ALL_T]);;
let SOURCE_KEY_MAP_RESOLVES = prove
 (`!support ds holes i e. ALL(source_constsResolve support)(APPEND ds holes) /\ source_nestKeyMap ds holes i=SOME e ==>
   source_constsResolve support e`,
  REWRITE_TAC[SOURCE_KEY_MAP_APPEND;SOURCE_NTH_OPTION_RUN] THEN MESON_TAC[ALL_MEM;MEM_EL]);;
let SOURCE_CANON_CREST_RESOLVES = prove
 (`!support names us n ty crest. source_constsResolve support ty /\ source_nestCanonCrest names us n ty=SOME crest ==>
   source_constsResolve support crest`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CANON_CREST;SOURCE_OPTION_MAP_SOME] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_REPLACE_APPS_RESOLVES THEN CONJ_TAC THENL [MESON_TAC[SOURCE_CANON_SUB_RESOLVES];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_INST_PIS_RESOLVES THEN MAP_EVERY EXISTS_TAC[`source_nestPhs n`;`ty:kexpr`] THEN
  ASM_REWRITE_TAC[SOURCE_PHS_RESOLVES]);;
let SOURCE_CREST_RESOLVES = prove
 (`!support names us ds holes ty crest. source_constsResolve support ty /\ ALL(source_constsResolve support)(APPEND ds holes) /\
   source_nestCrest names us ds holes ty=SOME crest ==> source_constsResolve support crest`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CREST;SOURCE_OPTION_MAP_SOME] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_REPLACE_FVARS_RESOLVES THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_KEY_MAP_RESOLVES];ASM_MESON_TAC[SOURCE_CANON_CREST_RESOLVES]]);;
let source_resolution_crest_theorems=[
 "SOURCE_INST_PIS_RESOLVES",SOURCE_INST_PIS_RESOLVES;
 "SOURCE_APP_HOLE_RESOLVES",SOURCE_APP_HOLE_RESOLVES;
 "SOURCE_REPLACE_APPS_RESOLVES",SOURCE_REPLACE_APPS_RESOLVES;
 "SOURCE_REPLACE_FVARS_RESOLVES",SOURCE_REPLACE_FVARS_RESOLVES;
 "SOURCE_CANON_SUB_RESOLVES",SOURCE_CANON_SUB_RESOLVES;
 "SOURCE_PHS_RESOLVES",SOURCE_PHS_RESOLVES;
 "SOURCE_KEY_MAP_RESOLVES",SOURCE_KEY_MAP_RESOLVES;
 "SOURCE_CANON_CREST_RESOLVES",SOURCE_CANON_CREST_RESOLVES;
 "SOURCE_CREST_RESOLVES",SOURCE_CREST_RESOLVES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION CREST VERIFIED] %s\n%!" name)source_resolution_crest_theorems;;
