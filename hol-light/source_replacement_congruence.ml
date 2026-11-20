(* Whole-application replacement followed by free-variable replacement
   depends only on the replaced images and the original free variables.
   This is the group-order transport used by the actual container crest. *)
open Con_leche;;
open Source_nest_syntax;;
let SOURCE_REPLACEMENT_CHOICE = prove
 (`!f g p q a b.
   source_optionMap(source_replaceFVars f)p=source_optionMap(source_replaceFVars g)q /\
   source_replaceFVars f a=source_replaceFVars g b ==>
   source_replaceFVars f(match p with SOME h -> h | NONE -> a)=
   source_replaceFVars g(match q with SOME h -> h | NONE -> b)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `p:kexpr option`(cases "option")) THEN
  STRUCT_CASES_TAC(ISPEC `q:kexpr option`(cases "option")) THEN
  REWRITE_TAC[SOURCE_OPTION_MAP;distinctness "option";injectivity "option"] THEN MESON_TAC[]);;
let SOURCE_APP_HOLE_REPLACEMENT_IMAGES = prove
 (`!f g u v b n e.
   (!c ls. source_optionMap(source_replaceFVars u)(f c ls)=
           source_optionMap(source_replaceFVars v)(g c ls)) ==>
   source_optionMap(source_replaceFVars u)(source_appHole f b n e)=
   source_optionMap(source_replaceFVars v)(source_appHole g b n e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_APP_HOLE] THEN
  STRUCT_CASES_TAC(ISPEC `source_phApp b e n`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_OPTION_BIND;SOURCE_OPTION_MAP]);;
let SOURCE_REPLACE_APPS_REPLACE_FVARS_CONGR = prove
 (`!e f g u v b n d.
   (!c ls. source_optionMap(source_replaceFVars u)(f c ls)=
           source_optionMap(source_replaceFVars v)(g c ls)) /\
   (!i. i<d ==> u i=v i) /\ source_fvarRange e<=d ==>
   source_replaceFVars u(source_replaceApps f b n e)=
   source_replaceFVars v(source_replaceApps g b n e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_REPLACE_FVARS];
    REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_FVARRANGE;LE_SUC_LT;SOURCE_REPLACE_APPS;SOURCE_REPLACE_FVARS] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[];
    REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_REPLACE_FVARS];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_REPLACE_APPS] THEN
    MATCH_MP_TAC SOURCE_REPLACEMENT_CHOICE THEN
    REWRITE_TAC[SOURCE_REPLACE_FVARS] THEN MATCH_MP_TAC SOURCE_APP_HOLE_REPLACEMENT_IMAGES THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_FVARRANGE;UC_MAX_LE] THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_REPLACE_APPS] THEN
    MATCH_MP_TAC SOURCE_REPLACEMENT_CHOICE THEN CONJ_TAC THENL
     [MATCH_MP_TAC SOURCE_APP_HOLE_REPLACEMENT_IMAGES THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SOURCE_REPLACE_FVARS] THEN ASM_MESON_TAC[]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_FVARRANGE;UC_MAX_LE;SOURCE_REPLACE_APPS;SOURCE_REPLACE_FVARS] THEN ASM_MESON_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_FVARRANGE;UC_MAX_LE;SOURCE_REPLACE_APPS;SOURCE_REPLACE_FVARS] THEN ASM_MESON_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_FVARRANGE;UC_MAX_LE;SOURCE_REPLACE_APPS;SOURCE_REPLACE_FVARS] THEN ASM_MESON_TAC[];
    REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_REPLACE_FVARS];
    REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[SOURCE_FVARRANGE;SOURCE_REPLACE_APPS;SOURCE_REPLACE_FVARS] THEN ASM_MESON_TAC[]]);;
let source_replacement_congruence_theorems=[
 "SOURCE_REPLACEMENT_CHOICE",SOURCE_REPLACEMENT_CHOICE;
 "SOURCE_APP_HOLE_REPLACEMENT_IMAGES",SOURCE_APP_HOLE_REPLACEMENT_IMAGES;
 "SOURCE_REPLACE_APPS_REPLACE_FVARS_CONGR",SOURCE_REPLACE_APPS_REPLACE_FVARS_CONGR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE REPLACEMENT CONGRUENCE VERIFIED] %s\n%!" name)source_replacement_congruence_theorems;;
