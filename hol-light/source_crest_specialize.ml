(* Successive fresh-field specialization commutes with canonical hole
   replacement. All arguments are the actual erased opening variables. *)
open Con_leche;;
open Source_crest_fresh_open;;
open Source_opened_placeholders;;
let SOURCE_REPLACE_APPS_SPECIALIZE = prove
 (`!args e tail f b n.
   ALL(\a. ?v A. a=EFVar v A /\ b+n<=v)args /\
   (!c us h. f c us=SOME h ==> ?i ty. h=EFVar i ty) /\
   source_instPisWith args e=SOME tail ==>
   source_instPisWith args(source_replaceApps f b n e)=SOME(source_replaceApps f b n tail)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_INST_PIS_WITH;ALL;injectivity "option"] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_INST_PIS_WITH;distinctness "option";ALL] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SOURCE_REPLACE_APPS;SOURCE_INST_PIS_WITH] THEN
  SUBGOAL_THEN `source_inst1(EFVar v A)0(source_replaceApps f b n a1)=
    source_replaceApps f b n(source_inst1(EFVar v A)0 a1)` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SOURCE_REPLACE_APPS_FRESH_OPEN THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let SOURCE_CANON_APPS_OPENED_SPECIALIZE = prove
 (`!n e d vars tail names us np.
   np<=d /\ source_openPisAtFvars n e d=SOME(vars,tail) ==>
   source_instPisWith(source_openPhs n d)
     (source_replaceApps(source_nestCanonSub names us np)0 np(source_eraseFVarTys e))=
   SOME(source_replaceApps(source_nestCanonSub names us np)0 np(source_eraseFVarTys tail))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_REPLACE_APPS_SPECIALIZE THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES] THEN ASM_MESON_TAC[SOURCE_OPEN_PHS_FRESH];
    REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_CANON_SUB] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[distinctness "option";SOURCE_OPTION_MAP_SOME] THEN MESON_TAC[];
    ASM_MESON_TAC[SOURCE_OPEN_PIS_ERASED_SPECIALIZE]]);;
let source_crest_specialize_theorems=[
 "SOURCE_REPLACE_APPS_SPECIALIZE",SOURCE_REPLACE_APPS_SPECIALIZE;
 "SOURCE_CANON_APPS_OPENED_SPECIALIZE",SOURCE_CANON_APPS_OPENED_SPECIALIZE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CREST SPECIALIZE VERIFIED] %s\n%!" name)source_crest_specialize_theorems;;
