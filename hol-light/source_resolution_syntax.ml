(* Raw name support, including literal dependencies and erased annotations,
   is preserved by the exact source substitution and spine operations. *)
open Con_leche;;
open Source_typed_field_transfer;;
let SOURCE_RESOLVE_LEVELS = prove
 (`!e env ks us. source_constsResolve env(source_instantiateLevels ks us e) <=> source_constsResolve env e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CONSTS_RESOLVE;SOURCE_INSTANTIATELEVELS] THEN MESON_TAC[]);;
let SOURCE_RESOLVE_ABSTRACT = prove
 (`!e env i k. source_constsResolve env e ==> source_constsResolve env(source_abstract1 i k e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CONSTS_RESOLVE;SOURCE_ABSTRACT1] THEN REPEAT STRIP_TAC THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_CONSTS_RESOLVE]) THEN ASM_MESON_TAC[]);;
let SOURCE_RESOLVE_CLOSE = prove
 (`!e env d k. source_constsResolve env e ==> source_constsResolve env(source_closeN d k e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CONSTS_RESOLVE;SOURCE_CLOSEN] THEN MESON_TAC[]);;
let SOURCE_RESOLVE_INSTANTIATE = prove
 (`!e env v k. source_constsResolve env e /\ source_constsResolve env v ==> source_constsResolve env(source_inst1 v k e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CONSTS_RESOLVE;SOURCE_INST1] THEN REPEAT STRIP_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_CONSTS_RESOLVE]) THEN ASM_MESON_TAC[]);;
let SOURCE_RESOLVE_HEAD = prove
 (`!e env. source_constsResolve env e ==> source_constsResolve env(getAppFn e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[getAppFn;SOURCE_CONSTS_RESOLVE] THEN MESON_TAC[]);;
let SOURCE_RESOLVE_ARGS = prove
 (`!e env. source_constsResolve env e ==> ALL(source_constsResolve env)(getAppArgs e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[getAppArgs;SOURCE_CONSTS_RESOLVE;ALL;ALL_APPEND] THEN MESON_TAC[]);;
let SOURCE_RESOLVE_APPS = prove
 (`!xs env f. source_constsResolve env f /\ ALL(source_constsResolve env)xs ==> source_constsResolve env(mkAppN f xs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[mkAppN;ALL] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[SOURCE_CONSTS_RESOLVE]);;
let SOURCE_RESOLVE_TAKE = prove
 (`!xs env n. ALL(source_constsResolve env)xs ==> ALL(source_constsResolve env)(source_take n xs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_TAKE;ALL] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[ALL] THEN ASM_MESON_TAC[]);;
let SOURCE_RESOLVE_NTH = prove
 (`!xs env n. ALL(source_constsResolve env)xs ==> source_constsResolve env(source_nth n xs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_NTH;ALL;SOURCE_CONSTS_RESOLVE] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;
let SOURCE_RESOLVE_INST_WALK = prove
 (`!e env f count d. source_constsResolve env e /\
   (!k depth. k<count ==> source_constsResolve env(f k depth)) ==>
   source_constsResolve env(source_instWalk f count e d)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_INST_WALK;SOURCE_CONSTS_RESOLVE] THEN REPEAT STRIP_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_CONSTS_RESOLVE]) THEN ASM_MESON_TAC[]);;
let SOURCE_RESOLVE_INST_BOUNDED = prove
 (`!fuel vs e env d. source_constsResolve env e /\ ALL(source_constsResolve env)vs ==>
   source_constsResolve env(source_instBounded fuel vs e d)`,
  INDUCT_TAC THEN REWRITE_TAC[SOURCE_INST_BOUNDED] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_RESOLVE_INST_WALK THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC[`k:num`;`depth:num`] THEN DISCH_TAC THEN BETA_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[SOURCE_RESOLVE_TAKE;SOURCE_RESOLVE_NTH]);;
let SOURCE_RESOLVE_BULK = prove
 (`!vs e env d. source_constsResolve env e /\ ALL(source_constsResolve env)vs ==>
   source_constsResolve env(source_instantiateList vs e d)`,
  REWRITE_TAC[SOURCE_INSTANTIATE_LIST] THEN MESON_TAC[SOURCE_RESOLVE_INST_BOUNDED]);;
let SOURCE_RESOLVE_INST_SPINE = prove
 (`!xs env k e. source_constsResolve env e /\ ALL(source_constsResolve env)xs ==>
   source_constsResolve env(source_instSpine xs k e)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[SOURCE_INST_SPINE;ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_RESOLVE_INSTANTIATE]);;
let SOURCE_RESOLVED_GROWTH = prove
 (`!env out n. source_lookupGrowth env out /\ source_resolved env n ==> source_resolved out n`,
  REWRITE_TAC[SOURCE_LOOKUP_GROWTH;SOURCE_RESOLVED] THEN MESON_TAC[cases "option";distinctness "option"]);;
let SOURCE_RESOLVE_LOOKUP_GROWTH = prove
 (`!e env out. source_lookupGrowth env out /\ source_constsResolve env e ==> source_constsResolve out e`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_CONSTS_RESOLVE;GSYM ALL_MEM] THEN MESON_TAC[SOURCE_RESOLVED_GROWTH]);;
let SOURCE_RESOLUTION_CALLS = new_definition
 `source_resolutionCalls support env r <=>
   (!cheap d e v. source_constsResolve support e /\ source_call_whnfcore r cheap env d e=INR v ==> source_constsResolve support v) /\
   (!d e v. source_constsResolve support e /\ source_call_whnf r env d e=INR v ==> source_constsResolve support v) /\
   (!d e v. source_constsResolve support e /\ source_call_infer r env d e=INR v ==> source_constsResolve support v) /\
   (!d e v. source_constsResolve support e /\ source_call_inferio r env d e=INR v ==> source_constsResolve support v)`;;
let source_resolution_syntax_theorems=[
 "SOURCE_RESOLVE_LEVELS",SOURCE_RESOLVE_LEVELS;
 "SOURCE_RESOLVE_ABSTRACT",SOURCE_RESOLVE_ABSTRACT;
 "SOURCE_RESOLVE_CLOSE",SOURCE_RESOLVE_CLOSE;
 "SOURCE_RESOLVE_INSTANTIATE",SOURCE_RESOLVE_INSTANTIATE;
 "SOURCE_RESOLVE_HEAD",SOURCE_RESOLVE_HEAD;
 "SOURCE_RESOLVE_ARGS",SOURCE_RESOLVE_ARGS;
 "SOURCE_RESOLVE_APPS",SOURCE_RESOLVE_APPS;
 "SOURCE_RESOLVE_TAKE",SOURCE_RESOLVE_TAKE;
 "SOURCE_RESOLVE_NTH",SOURCE_RESOLVE_NTH;
 "SOURCE_RESOLVE_INST_WALK",SOURCE_RESOLVE_INST_WALK;
 "SOURCE_RESOLVE_INST_BOUNDED",SOURCE_RESOLVE_INST_BOUNDED;
 "SOURCE_RESOLVE_BULK",SOURCE_RESOLVE_BULK;
 "SOURCE_RESOLVE_INST_SPINE",SOURCE_RESOLVE_INST_SPINE;
 "SOURCE_RESOLVED_GROWTH",SOURCE_RESOLVED_GROWTH;
 "SOURCE_RESOLVE_LOOKUP_GROWTH",SOURCE_RESOLVE_LOOKUP_GROWTH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION SYNTAX VERIFIED] %s\n%!" name)source_resolution_syntax_theorems;;
