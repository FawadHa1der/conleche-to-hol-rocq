(* Exact sort checks, fresh opening and projection substitution under source
   depth renaming. Projection-body closure is the retained table invariant. *)
open Con_leche;;
open Source_inference;;
open Source_projection_frames;;
open Source_shift_calls;;
open Source_shift_leaves;;
open Source_shift_bulk;;
let SOURCE_DEPTH_OPENING = prove
 (`!p d body ty. p<=d ==> source_depthShift p(source_inst1(EFVar d ty)0 body)=
   source_inst1(EFVar(SUC d)(source_depthShift p ty))0(source_depthShift p body)`,
  SIMP_TAC[SOURCE_DEPTH_SHIFT_INST;SOURCE_DEPTH_SHIFT]);;
let SOURCE_DEPTH_ENSURE_SORT = prove
 (`!env r p d e. source_callsShift env r /\ p<=d /\ source_frame d e ==>
   source_ensureSort r env(SUC d)(source_depthShift p e)=source_ensureSort r env d e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_ENSURE_SORT] THEN
  MATCH_MP_TAC SOURCE_DEPTH_BIND_SAME THEN EXISTS_TAC `source_depthShift p` THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_CALLS_SHIFT;SOURCE_UNARY_SHIFT];
    GEN_TAC THEN DISCH_TAC THEN STRUCT_CASES_TAC(ISPEC `a:kexpr`(cases "kexpr")) THEN
    REWRITE_TAC[SOURCE_DEPTH_SHIFT] THEN TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[])]);;
let SOURCE_DEPTH_TYPE_AT = prove
 (`!entry us args pe p. source_fvarRange(source_pe_body entry)=0 ==>
   source_typeAt entry us(MAP(source_depthShift p)args)(source_depthShift p pe)=
    source_depthShift p(source_typeAt entry us args pe)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_depthShift p(source_pe_body entry)=source_pe_body entry` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_DEPTH_SHIFT_SELF THEN ASM_REWRITE_TAC[LE_0];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_TYPE_AT] THEN
  MP_TAC(SPECL[`p:num`;`CONS(pe:kexpr)(REVERSE(args:kexpr list))`;
   `source_instantiateLevels(source_pe_levelparams entry)us(source_pe_body entry)`;`0`] SOURCE_DEPTH_INSTANTIATE_LIST) THEN
  ASM_REWRITE_TAC[SOURCE_DEPTH_SHIFT_LEVELS;MAP;MAP_REVERSE]);;
let SOURCE_DEPTH_INFER_PROJECTION = prove
 (`!env sn i pe te p. source_projectionScoped env ==>
   source_inferProjection env sn i(source_depthShift p pe)(source_depthShift p te)=
    source_depthMap(source_depthShift p)(source_inferProjection env sn i pe te)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_INFER_PROJECTION;SOURCE_DEPTH_SHIFT_HEAD;SOURCE_DEPTH_SHIFT_ARGS;LENGTH_MAP] THEN
  STRUCT_CASES_TAC(ISPEC `getAppFn te`(cases "kexpr")) THEN REWRITE_TAC[SOURCE_DEPTH_SHIFT;SOURCE_FAIL;SOURCE_DEPTH_MAP] THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_DEPTH_MAP]) THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_THEN `entry:proj_entry` ASSUME_TAC)(ISPEC `Env_findProj env a0 i`(cases "option")) THEN
  ASM_REWRITE_TAC[SOURCE_DEPTH_MAP;SOURCE_FAIL] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_GUARD;SOURCE_FAIL;SOURCE_BIND;SOURCE_DEPTH_MAP]) THEN
  AP_TERM_TAC THEN MATCH_MP_TAC SOURCE_DEPTH_TYPE_AT THEN ASM_MESON_TAC[SOURCE_PROJECTION_SCOPED]);;
let source_shift_infer_guards_theorems = [
 "SOURCE_DEPTH_OPENING",SOURCE_DEPTH_OPENING;
 "SOURCE_DEPTH_ENSURE_SORT",SOURCE_DEPTH_ENSURE_SORT;
 "SOURCE_DEPTH_TYPE_AT",SOURCE_DEPTH_TYPE_AT;
 "SOURCE_DEPTH_INFER_PROJECTION",SOURCE_DEPTH_INFER_PROJECTION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE SHIFT INFER GUARDS VERIFIED] %s\n%!" name)source_shift_infer_guards_theorems;;
