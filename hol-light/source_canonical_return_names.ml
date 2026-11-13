(* Canonical member replacement removes the parameter prefix and preserves
   prior-environment support of every remaining index argument. *)
open Con_leche;;
open Source_return_names;;
let SOURCE_DROP_ZERO = prove
 (`!xs:A list. source_drop 0 xs=xs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_DROP]);;
let SOURCE_ERASE_IDEMPOTENT = prove
 (`!e. source_eraseFVarTys(source_eraseFVarTys e)=source_eraseFVarTys e`,
  MATCH_MP_TAC expr_INDUCT THEN REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS] THEN MESON_TAC[]);;
let SOURCE_RETURN_NAMES_ERASE = prove
 (`!support np e. source_returnNames support np(source_eraseFVarTys e) <=> source_returnNames support np e`,
  REWRITE_TAC[SOURCE_RETURN_NAMES;GSYM SOURCE_ERASE_PI_RESULT;SOURCE_ERASE_APP_ARGS;
    SOURCE_DROP_MAP;ALL_MAP;o_DEF;SOURCE_ERASE_IDEMPOTENT]);;
let SOURCE_CANON_ERASE_RESOLVES = prove
 (`!support names us np e. source_constsResolve support(source_eraseFVarTys e) ==>
   source_constsResolve support(source_eraseFVarTys(source_replaceApps(source_nestCanonSub names us np)0 np e))`,
  REWRITE_TAC[SOURCE_ERASE_CANON_APPS] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_REPLACE_APPS_RESOLVES THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[SOURCE_CANON_SUB_RESOLVES]);;
let SOURCE_CANONICAL_RETURN_NAMES = prove
 (`!support e np c us names m. source_returnPrefix np(source_piResult e)=SOME(c,us) /\
   source_findIndex c names=SOME m /\ source_returnNames support np e ==>
   source_returnNames support 0(source_replaceApps(source_nestCanonSub names us np)0 np e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_RETURN_NAMES;SOURCE_DROP_ZERO;SOURCE_PI_RESULT_CANON_APPS] THEN
  MP_TAC(SPECL[`source_piResult e`;`np:num`;`c:kname`;`us:klevel list`;`names:kname list`;`m:num`]
    SOURCE_CANONICAL_RETURN_REPLACE) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[SOURCE_MKAPPN_ARGS;getAppArgs;APPEND;ALL_MAP;o_DEF] THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SOURCE_CANON_ERASE_RESOLVES THEN
  ASM_MESON_TAC[SOURCE_RETURN_NAMES;ALL_MEM]);;
let source_canonical_return_names_theorems=[
 "SOURCE_DROP_ZERO",SOURCE_DROP_ZERO;
 "SOURCE_ERASE_IDEMPOTENT",SOURCE_ERASE_IDEMPOTENT;
 "SOURCE_RETURN_NAMES_ERASE",SOURCE_RETURN_NAMES_ERASE;
 "SOURCE_CANON_ERASE_RESOLVES",SOURCE_CANON_ERASE_RESOLVES;
 "SOURCE_CANONICAL_RETURN_NAMES",SOURCE_CANONICAL_RETURN_NAMES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CANONICAL RETURN NAMES VERIFIED] %s\n%!" name)source_canonical_return_names_theorems;;
