(* The actual seed canonicalizer and annotation-restoring key map round
   trip to the original bounded class argument after root-hole readback. *)
open Con_leche;;
open Source_seed_canonical_hole;;
open Source_restored_application_replacement;;
open Source_restoration_erasure_congruence;;
open Source_matched_application_range;;
open Source_positivity_root_class_selection;;
open Source_crest_key_erasure;;
open Source_nest_root;;
open Source_nest_records;;
let SOURCE_SEED_CANONICAL_READBACK = prove
 (`!ctx e. MAP source_eraseFVarTys(source_ctxParams ctx)=source_openPhs(source_ctxNumParams ctx)0 ==>
   source_eraseFVarTys(source_replaceFVars(source_nestHoleImg ctx[])
    (source_replaceApps(source_nestCanonSub(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxNumParams ctx))
     0(source_ctxNumParams ctx)e))=
   source_eraseFVarTys(source_replaceFVars(source_nestHoleImg ctx[])e)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_RESTORED_REPLACE_APPS THEN
  MAP_EVERY X_GEN_TAC[`sub:kexpr`;`h:kexpr`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `source_fvarRange sub<=source_ctxNumParams ctx` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_nestCanonSub(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxNumParams ctx)`;
     `0`;`source_ctxNumParams ctx`;`sub:kexpr`;`h:kexpr`]SOURCE_APP_HOLE_FVAR_RANGE) THEN ASM_REWRITE_TAC[ADD_CLAUSES];ALL_TAC] THEN
  SUBGOAL_THEN `source_replaceFVars(source_nestHoleImg ctx[])sub=sub` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_POS_ROOT_PARAMETER_READBACK THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  REWRITE_TAC[ASSUME `source_replaceFVars(source_nestHoleImg ctx[])sub=sub`] THEN
  MATCH_MP_TAC SOURCE_SEED_CANONICAL_HOLE_READBACK THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
let SOURCE_SEED_BOUNDED_CANONICAL_READBACK = prove
 (`!ctx e. MAP source_eraseFVarTys(source_ctxParams ctx)=source_openPhs(source_ctxNumParams ctx)0 /\
   source_fvarRange e<=source_ctxNumParams ctx ==>
   source_eraseFVarTys(source_replaceFVars(source_nestHoleImg ctx[])
    (source_replaceApps(source_nestCanonSub(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxNumParams ctx))
     0(source_ctxNumParams ctx)e))=source_eraseFVarTys e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`e:kexpr`]SOURCE_SEED_CANONICAL_READBACK) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  ASM_SIMP_TAC[SOURCE_POS_ROOT_PARAMETER_READBACK]);;
let SOURCE_SEED_ARGUMENT_READBACK = prove
 (`!ctx holes e. source_boundVariables(APPEND(source_ctxParams ctx)holes) /\
   MAP source_eraseFVarTys(source_ctxParams ctx)=source_openPhs(source_ctxNumParams ctx)0 /\
   source_fvarRange e<=source_ctxNumParams ctx ==>
   source_eraseFVarTys(source_replaceFVars(source_nestHoleImg ctx[])
    (source_replaceFVars(source_nestKeyMap(source_ctxParams ctx)holes)
     (source_replaceApps(source_nestCanonSub(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxNumParams ctx))
      0(source_ctxNumParams ctx)e)))=source_eraseFVarTys e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `source_eraseFVarTys(source_replaceFVars(source_nestHoleImg ctx[])
    (source_replaceApps(source_nestCanonSub(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxNumParams ctx))
     0(source_ctxNumParams ctx)e))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_RESTORATION_ERASE_CONGRUENCE THEN MATCH_MP_TAC SOURCE_ERASE_KEY_MAP THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC SOURCE_SEED_BOUNDED_CANONICAL_READBACK THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;
let SOURCE_SEED_RESTORED_ARGUMENTS = prove
 (`!ctx holes name us ds np. source_boundVariables(APPEND(source_ctxParams ctx)holes) /\
   MAP source_eraseFVarTys(source_ctxParams ctx)=source_openPhs(source_ctxNumParams ctx)0 /\
   ALL(\e. source_fvarRange e<=source_ctxNumParams ctx)ds ==>
   MAP source_eraseFVarTys(MAP(source_replaceFVars(source_nestHoleImg ctx[]))
    (source_keyArgs(FST(source_nestSeedOf ctx holes name us ds np))))=MAP source_eraseFVarTys ds`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[SOURCE_NEST_SEED_OF;FST;SOURCE_KEYARGS;GSYM MAP_o;o_DEF] THEN MATCH_MP_TAC MAP_EQ THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN MATCH_MP_TAC SOURCE_SEED_ARGUMENT_READBACK THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[ALL_MEM]);;
let source_seed_argument_roundtrip_theorems=[
 "SOURCE_SEED_CANONICAL_READBACK",SOURCE_SEED_CANONICAL_READBACK;
 "SOURCE_SEED_BOUNDED_CANONICAL_READBACK",SOURCE_SEED_BOUNDED_CANONICAL_READBACK;
 "SOURCE_SEED_ARGUMENT_READBACK",SOURCE_SEED_ARGUMENT_READBACK;
 "SOURCE_SEED_RESTORED_ARGUMENTS",SOURCE_SEED_RESTORED_ARGUMENTS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SEED ARGUMENT ROUNDTRIP VERIFIED] %s\n%!" name)source_seed_argument_roundtrip_theorems;;
