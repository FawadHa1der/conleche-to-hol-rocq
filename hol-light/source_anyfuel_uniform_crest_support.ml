(* Arbitrary current fuel with actual mixed-fuel prefix provenance.
   Generic carrier/LFP and source-operation theorems are reused unchanged;
   the original fixed-fuel theorem is retained in its original module. *)
open Con_leche;;
open Source_accepted_root_records;;
open Source_anyfuel_literal_prior;;
open Source_anyfuel_prefix;;
open Source_anyfuel_projection_input_support;;
open Source_block_shape;;
open Source_canonical_dependency_support;;
open Source_declaration_checks;;
open Source_defeq_body;;
open Source_literal_prior;;
open Source_nest_context;;
open Source_nest_root;;
open Source_projection_run;;
open Source_resolution_context;;
open Source_resolution_crest;;
open Source_resolution_pullback;;
open Source_resolution_syntax;;
open Source_uniform_crest_support;;

let SOURCE_ANYFUEL_CHECKED_UNIFORM_CREST_PRIOR = prove
 (`!mode anyFuel env p isRec out cvs p1 ctx holes cv crest.
   source_projectionNames env /\ source_storedResolved env env /\
   source_checkBlockInds(source_pureKnot mode anyFuel)env p isRec=INR(out,cvs,p1) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,holes) /\
   source_checkConstantVal(source_pureKnot mode anyFuel)out cv=INR T /\ source_nestUniformOk ctx cv /\
   source_nestCrest(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)holes
     (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_ctxLps ctx))(cv_type cv))=SOME crest ==>
   source_constsResolve env crest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxNames ctx=source_memberNames p1 /\ LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx`
    STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[Source_accepted_root_records.SOURCE_BLOCK_CONTEXT_GEOMETRY];ALL_TAC] THEN
  UNDISCH_TAC `source_nestCrest(source_ctxNames ctx)(MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)holes
    (source_instantiateLevels(cv_lparams cv)(MAP LParam(source_ctxLps ctx))(cv_type cv))=SOME crest` THEN
  REWRITE_TAC[SOURCE_NEST_CREST;SOURCE_OPTION_MAP_SOME] THEN
  DISCH_THEN(X_CHOOSE_THEN `canon:kexpr` STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SOURCE_REPLACE_FVARS_RESOLVES THEN CONJ_TAC THENL
   [ASM_MESON_TAC[SOURCE_KEY_MAP_RESOLVES;SOURCE_ACCEPTED_BLOCK_CONTEXT_RESOLVES];
    MATCH_MP_TAC SOURCE_ANYFUEL_CHECKED_UNIFORM_CANON_PRIOR THEN
    MAP_EVERY EXISTS_TAC[`mode:source_mode`;`anyFuel:num`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;
      `p1:source_block_shape`;`ctx:source_nest_ctx`;`cv:constant_val`] THEN
    ASM_REWRITE_TAC[SOURCE_NEST_ROOT_CANON] THEN ASM_MESON_TAC[]]);;

let SOURCE_ANYFUEL_CHECKED_UNIFORM_CANON_PRIOR = prove
 (`!mode anyFuel env p isRec out cvs p1 ctx cv crest.
   source_projectionNames env /\ source_storedResolved env env /\
   source_checkBlockInds(source_pureKnot mode anyFuel)env p isRec=INR(out,cvs,p1) /\
   source_ctxNames ctx=source_memberNames p1 /\
   source_checkConstantVal(source_pureKnot mode anyFuel)out cv=INR T /\ source_nestUniformOk ctx cv /\
   source_nestRootCanon ctx cv=SOME crest ==> source_constsResolve env crest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~source_nestOcc(source_ctxNames ctx)0 0 crest` ASSUME_TAC THENL
   [UNDISCH_TAC `source_nestUniformOk ctx cv` THEN ASM_REWRITE_TAC[SOURCE_NEST_UNIFORM_OK] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_constsResolve out(cv_type cv) /\ source_fvarRange(cv_type cv)=0` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_CONSTANT_RUN;SOURCE_HAS_FVAR];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_UNIFORM_CANON_PRIOR THEN
  MAP_EVERY EXISTS_TAC[`out:kenv`;`source_ctxNames ctx`;`MAP LParam(source_ctxLps ctx)`;`source_ctxNumParams ctx`;
    `source_instantiateLevels(cv_lparams cv)(MAP LParam(source_ctxLps ctx))(cv_type cv)`] THEN
  ASM_REWRITE_TAC[SOURCE_RESOLVE_LEVELS;SOURCE_LEVELS_RANGE;SOURCE_EXTERNAL_LEVELS_SUPPORT] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_EXTERNAL_DEPENDENCIES] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[SOURCE_ANYFUEL_CHECKED_FORMER_PROJECTION_SUPPORT];
      MATCH_MP_TAC SOURCE_LITERAL_EXTERNAL_SUPPORT THEN
      MATCH_MP_TAC SOURCE_ANYFUEL_CHECKED_FORMER_LITERAL_PRIOR THEN
      MAP_EVERY EXISTS_TAC[`mode:source_mode`;`anyFuel:num`;`source_pureKnot mode anyFuel`;`p:source_block_shape`;`isRec:bool`;
        `out:kenv`;`cvs:constant_val list`;`p1:source_block_shape`] THEN ASM_REWRITE_TAC[]];
    ASM_MESON_TAC[SOURCE_NEST_ROOT_CANON];
    REWRITE_TAC[SOURCE_RESOLVED] THEN ASM_MESON_TAC[SOURCE_ACCEPTED_FORMERS_OUTSIDE]]);;
let source_anyfuel_uniform_crest_support_theorems=[
 "SOURCE_ANYFUEL_CHECKED_UNIFORM_CREST_PRIOR",SOURCE_ANYFUEL_CHECKED_UNIFORM_CREST_PRIOR;
 "SOURCE_ANYFUEL_CHECKED_UNIFORM_CANON_PRIOR",SOURCE_ANYFUEL_CHECKED_UNIFORM_CANON_PRIOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ANYFUEL CONSTRUCTOR VERIFIED] %s\n%!" name)source_anyfuel_uniform_crest_support_theorems;;
