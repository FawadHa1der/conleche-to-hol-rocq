(* Uniformity deliberately ignores free-variable annotations.  Canonical
   annotations nevertheless resolve in the prior environment: the input is
   closed and every introduced placeholder has the literal Sort 0 type. *)
open Con_leche;;
open Source_resolution_crest;;
let SOURCE_ANNOTATIONS_RESOLVE = new_recursive_definition expr_RECURSION
 `(!env i. source_annotationsResolve env(EBVar i) <=> T) /\
  (!env i ty. source_annotationsResolve env(EFVar i ty) <=> source_constsResolve env ty) /\
  (!env u. source_annotationsResolve env(ESort u) <=> T) /\
  (!env n us. source_annotationsResolve env(EConst n us) <=> T) /\
  (!env a b. source_annotationsResolve env(EApp a b) <=> source_annotationsResolve env a /\ source_annotationsResolve env b) /\
  (!env a b. source_annotationsResolve env(ELam a b) <=> source_annotationsResolve env a /\ source_annotationsResolve env b) /\
  (!env a b. source_annotationsResolve env(EForall a b) <=> source_annotationsResolve env a /\ source_annotationsResolve env b) /\
  (!env a b c. source_annotationsResolve env(ELet a b c) <=> source_annotationsResolve env a /\ source_annotationsResolve env b /\ source_annotationsResolve env c) /\
  (!env l. source_annotationsResolve env(ELit l) <=> T) /\
  (!env n i e. source_annotationsResolve env(EProj n i e) <=> source_annotationsResolve env e)`;;
let SOURCE_RAW_ANNOTATION_SUPPORT = prove
 (`!e env. source_constsResolve env e ==> source_annotationsResolve env e`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[SOURCE_CONSTS_RESOLVE;SOURCE_ANNOTATIONS_RESOLVE] THEN MESON_TAC[]);;
let SOURCE_CLOSED_ANNOTATION_SUPPORT = prove
 (`!e env. source_fvarRange e=0 ==> source_annotationsResolve env e`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[SOURCE_FVARRANGE;SOURCE_ANNOTATIONS_RESOLVE;LEVEL_MAX_ZERO;NOT_SUC] THEN MESON_TAC[]);;
let SOURCE_LEVEL_ANNOTATION_SUPPORT = prove
 (`!e env ks vs. source_annotationsResolve env(source_instantiateLevels ks vs e) <=> source_annotationsResolve env e`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[SOURCE_INSTANTIATELEVELS;SOURCE_ANNOTATIONS_RESOLVE;SOURCE_RESOLVE_LEVELS] THEN MESON_TAC[]);;
let SOURCE_INST_ANNOTATION_SUPPORT = prove
 (`!e env v k. source_annotationsResolve env e /\ source_annotationsResolve env v ==>
   source_annotationsResolve env(source_inst1 v k e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_INST1;SOURCE_ANNOTATIONS_RESOLVE] THEN REPEAT STRIP_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_ANNOTATIONS_RESOLVE]) THEN ASM_MESON_TAC[]);;
let SOURCE_INST_PIS_ANNOTATION_SUPPORT = prove
 (`!args e env tail. ALL(source_annotationsResolve env)args /\ source_annotationsResolve env e /\
   source_instPisWith args e=SOME tail ==> source_annotationsResolve env tail`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_INST_PIS_WITH;injectivity "option";ALL] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_INST_PIS_WITH;distinctness "option";ALL;SOURCE_ANNOTATIONS_RESOLVE] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`source_inst1 h 0 a1`;`env:kenv`;`tail:kexpr`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC SOURCE_INST_ANNOTATION_SUPPORT THEN ASM_REWRITE_TAC[]);;
let SOURCE_REPLACE_APPS_ANNOTATION_SUPPORT = prove
 (`!e env f b n. (!c us v. f c us=SOME v ==> source_annotationsResolve env v) /\ source_annotationsResolve env e ==>
   source_annotationsResolve env(source_replaceApps f b n e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_ANNOTATIONS_RESOLVE] THEN REPEAT STRIP_TAC THEN
  TRY(fun ((_,w)as g) ->
    if can(find_term(fun t -> type_of t= `:kexpr option`))w then failwith "option branch" else ASM_MESON_TAC[] g) THENL
   [DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `h:kexpr` ASSUME_TAC)(ISPEC `source_appHole f b n(EConst a0 a1)`(cases "option")) THEN
    ASM_REWRITE_TAC[SOURCE_ANNOTATIONS_RESOLVE] THEN ASM_MESON_TAC[SOURCE_APP_HOLE_ORIGIN];
    DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `h:kexpr` ASSUME_TAC)(ISPEC `source_appHole f b n(EApp a0 a1)`(cases "option")) THEN
    ASM_REWRITE_TAC[SOURCE_ANNOTATIONS_RESOLVE] THEN ASM_MESON_TAC[SOURCE_APP_HOLE_ORIGIN]]);;
let SOURCE_CANON_CREST_ANNOTATION_SUPPORT = prove
 (`!env names us n ty crest. source_fvarRange ty=0 /\ source_nestCanonCrest names us n ty=SOME crest ==>
   source_annotationsResolve env crest`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CANON_CREST;SOURCE_OPTION_MAP_SOME] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_REPLACE_APPS_ANNOTATION_SUPPORT THEN CONJ_TAC THENL
   [MESON_TAC[SOURCE_CANON_SUB_RESOLVES;SOURCE_RAW_ANNOTATION_SUPPORT];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_INST_PIS_ANNOTATION_SUPPORT THEN MAP_EVERY EXISTS_TAC[`source_nestPhs n`;`ty:kexpr`] THEN
  ASM_REWRITE_TAC[SOURCE_NEST_PHS;ALL_MAP;o_DEF;SOURCE_ANNOTATIONS_RESOLVE;SOURCE_CONSTS_RESOLVE;ALL_T] THEN
  ASM_MESON_TAC[SOURCE_CLOSED_ANNOTATION_SUPPORT]);;
let SOURCE_REPLACE_FVARS_ANNOTATION_SUPPORT = prove
 (`!e env f. (!i v. f i=SOME v ==> source_annotationsResolve env v) /\ source_annotationsResolve env e ==>
   source_annotationsResolve env(source_replaceFVars f e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_ANNOTATIONS_RESOLVE] THEN REPEAT STRIP_TAC THEN
  TRY(fun ((_,w)as g) ->
    if can(find_term(fun t -> type_of t= `:kexpr option`))w then failwith "option branch" else ASM_MESON_TAC[] g) THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `v:kexpr` ASSUME_TAC)(ISPEC `(f:num->kexpr option)a0`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_ANNOTATIONS_RESOLVE] THEN ASM_MESON_TAC[]);;
let SOURCE_CREST_ANNOTATION_SUPPORT = prove
 (`!env names us ds holes ty crest. source_fvarRange ty=0 /\ ALL(source_constsResolve env)(APPEND ds holes) /\
   source_nestCrest names us ds holes ty=SOME crest ==> source_annotationsResolve env crest`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CREST;SOURCE_OPTION_MAP_SOME] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_REPLACE_FVARS_ANNOTATION_SUPPORT THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_KEY_MAP_RESOLVES;SOURCE_RAW_ANNOTATION_SUPPORT];
    ASM_MESON_TAC[SOURCE_CANON_CREST_ANNOTATION_SUPPORT]]);;
let source_canonical_annotation_support_theorems=[
 "SOURCE_RAW_ANNOTATION_SUPPORT",SOURCE_RAW_ANNOTATION_SUPPORT;
 "SOURCE_CLOSED_ANNOTATION_SUPPORT",SOURCE_CLOSED_ANNOTATION_SUPPORT;
 "SOURCE_LEVEL_ANNOTATION_SUPPORT",SOURCE_LEVEL_ANNOTATION_SUPPORT;
 "SOURCE_INST_ANNOTATION_SUPPORT",SOURCE_INST_ANNOTATION_SUPPORT;
 "SOURCE_INST_PIS_ANNOTATION_SUPPORT",SOURCE_INST_PIS_ANNOTATION_SUPPORT;
 "SOURCE_REPLACE_APPS_ANNOTATION_SUPPORT",SOURCE_REPLACE_APPS_ANNOTATION_SUPPORT;
 "SOURCE_CANON_CREST_ANNOTATION_SUPPORT",SOURCE_CANON_CREST_ANNOTATION_SUPPORT;
 "SOURCE_REPLACE_FVARS_ANNOTATION_SUPPORT",SOURCE_REPLACE_FVARS_ANNOTATION_SUPPORT;
 "SOURCE_CREST_ANNOTATION_SUPPORT",SOURCE_CREST_ANNOTATION_SUPPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CANONICAL ANNOTATION SUPPORT VERIFIED] %s\n%!" name)source_canonical_annotation_support_theorems;;
