(* A member application replaced by the seed canonicalizer is restored
   to exactly its original erased syntax by the actual root hole image. *)
open Con_leche;;
open Source_seed_prefix_shape;;
open Source_block_shape;;
open Source_block_telescope;;
open Source_nest_context;;
open Source_nest_records;;
open Source_nest_syntax;;
open Source_target_params;;
open Source_checked_return_prefix;;
open Source_projected_member_metadata;;
open Source_recorded_row_exact;;
let SOURCE_SEED_CANONICAL_HOLE_READBACK = prove
 (`!ctx e h.
   source_appHole(source_nestCanonSub(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxNumParams ctx))
    0(source_ctxNumParams ctx)e=SOME h /\
   MAP source_eraseFVarTys(source_ctxParams ctx)=source_openPhs(source_ctxNumParams ctx)0 ==>
   source_eraseFVarTys(source_replaceFVars(source_nestHoleImg ctx[])h)=source_eraseFVarTys e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_APP_HOLE;SOURCE_OPTION_BIND_SOME] THEN
  DISCH_THEN(CONJUNCTS_THEN2(X_CHOOSE_THEN `q:kname#klevel list` STRIP_ASSUME_TAC)ASSUME_TAC) THEN
  MP_TAC(ASSUME `source_nestCanonSub(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxNumParams ctx)
    (FST(q:kname#klevel list))(SND q)=SOME h`) THEN
  REWRITE_TAC[SOURCE_NEST_CANON_SUB] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[distinctness "option";SOURCE_OPTION_MAP_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `h=EFVar(source_ctxNumParams ctx+i)(ESort LZero)` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_nthOption(source_ctxNames ctx)i=SOME(FST(q:kname#klevel list))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_FIND_INDEX_NTH THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `i<LENGTH(source_ctxNames ctx)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_getDefault(source_ctxNames ctx)i NAnon=FST(q:kname#klevel list)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_GET_DEFAULT_NTH THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  SUBGOAL_THEN `source_nestHoleImg ctx[](source_ctxNumParams ctx+i)=
    SOME(mkAppN(EConst(FST(q:kname#klevel list))(MAP LParam(source_ctxLps ctx)))(source_ctxParams ctx))`
    ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_HOLE_IMG;SOURCE_HI_AT;ADD_CLAUSES;LE_ADD;LT_ADD_LCANCEL;ADD_SUB2] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_eraseFVarTys e=mkAppN(EConst(FST(q:kname#klevel list))(SND q))
    (source_openPhs(source_ctxNumParams ctx)0)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_ctxNumParams ctx`;`0`;`e:kexpr`;`FST(q:kname#klevel list)`;`SND(q:kname#klevel list)`]
      SOURCE_PH_APP_ERASED_PREFIX) THEN ASM_REWRITE_TAC[PAIR];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_REPLACE_FVARS;SOURCE_ERASE_MKAPPN] THEN
  REWRITE_TAC[SOURCE_ERASE_FVAR_TYS;SOURCE_REPLACE_FVARS]);;
let source_seed_canonical_hole_theorems=["SOURCE_SEED_CANONICAL_HOLE_READBACK",SOURCE_SEED_CANONICAL_HOLE_READBACK];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SEED CANONICAL HOLE VERIFIED] %s\n%!" name)source_seed_canonical_hole_theorems;;
