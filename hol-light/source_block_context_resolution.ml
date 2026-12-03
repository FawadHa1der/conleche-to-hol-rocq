(* Successful context construction resolves each root hole name and
   retains the historical support of its actual parameter annotations. *)
open Con_leche;;
open Source_hole_annotations;;
open Source_resolution_context;;
open Source_resolution_stored;;
open Source_block_bindings;;
open Source_nest_records;;
open Source_nest_context;;
open Source_declaration_checks;;
let SOURCE_NEST_HOLE_NAMES_RESOLVED = prove
 (`!ctx env holes. source_ctxFind ctx=Env_find env /\ source_nestHoles ctx=SOME holes ==>
   ALL(source_resolved env)(source_ctxNames ctx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM ALL_EL] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`holes:kexpr list`;`i:num`]SOURCE_HOLE_ANNOTATION) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cv:constant_val`(X_CHOOSE_THEN `caps:ind_caps`
   (X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC))) THEN
  REWRITE_TAC[SOURCE_RESOLVED] THEN
  REWRITE_TAC[REWRITE_RULE[ASSUME `source_ctxFind ctx=Env_find env`;SOURCE_GET_DEFAULT;
    ASSUME `i<LENGTH(source_ctxNames ctx)`]
   (ASSUME `source_ctxFind ctx(source_getDefault(source_ctxNames ctx)i NAnon)=SOME(CIIndAll cv caps)`);
   distinctness "option"]);;
let SOURCE_BLOCK_NEST_SELF_RESOLVED = prove
 (`!env p cvs ctx holes. source_storedResolved env env /\
   ALL(\cv. source_constsResolve env(cv_type cv))cvs /\
   source_blockNestCtx p cvs(Env_find env)=INR(ctx,holes) ==>
   source_ctxFind ctx=Env_find env /\ ALL(source_resolved env)(source_ctxNames ctx) /\
   ALL(source_constsResolve env)(APPEND(source_ctxParams ctx)holes)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_ctxFind ctx=Env_find env /\ source_nestHoles ctx=SOME holes` STRIP_ASSUME_TAC THENL
   [MP_TAC(REWRITE_RULE[SOURCE_BLOCK_NEST_CONTEXT_RUN](ASSUME
     `source_blockNestCtx p cvs(Env_find env)=INR(ctx,holes)`)) THEN
    REWRITE_TAC[SOURCE_CTXFIND] THEN MESON_TAC[SOURCE_CTXFIND];ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_HOLE_NAMES_RESOLVED THEN EXISTS_TAC `holes:kexpr list` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC SOURCE_BLOCK_CONTEXT_RESOLVES THEN
    MAP_EVERY EXISTS_TAC[`p:source_block_shape`;`cvs:constant_val list`;`Env_find env`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MAP_EVERY X_GEN_TAC[`n:kname`;`cv:constant_val`;`caps:ind_caps`] THEN DISCH_TAC THEN
    MP_TAC(SPECL[`env:kenv`;`env:kenv`;`n:kname`;`CIIndAll cv caps`]SOURCE_STORED_RESOLVED_LOOKUP) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REWRITE_TAC[SOURCE_INFO_RESOLVED;toConstantVal] THEN SIMP_TAC[]]]);;
let source_block_context_resolution_theorems=[
 "SOURCE_NEST_HOLE_NAMES_RESOLVED",SOURCE_NEST_HOLE_NAMES_RESOLVED;
 "SOURCE_BLOCK_NEST_SELF_RESOLVED",SOURCE_BLOCK_NEST_SELF_RESOLVED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE BLOCK CONTEXT RESOLUTION VERIFIED] %s\n%!" name)source_block_context_resolution_theorems;;
