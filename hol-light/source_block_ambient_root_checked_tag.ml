(* Ambient call syntax and the root datum's declared universe valuation
   remain distinct. No agreement outside the block parameters is assumed. *)
open Con_leche;;
open Source_block_root_class_comparison;;
open Source_generated_own_parameter_prefix;;
open Source_block_seed_parameter_shape;;
open Source_checked_class_tag;;
open Source_class_frame_compatibility;;
open Source_generated_stored_maps;;
open Source_ctor_universe_values;;
open Source_graph_recursor_value;;
let SOURCE_BLOCK_AMBIENT_ROOT_CHECKED_TAG = prove
 (`!r env genEnv p cvs find ctx holes ctors rd classes tys tbl generated major S cval phi rootPhi rho prefix
   blocks current g c initial initialBase idx y evalEnv.
   ALL(\cv. source_fvarRange(cv_type cv)=0 /\ source_bvarBound(cv_type cv)=0)cvs /\
   source_blockNestCtx p cvs find=INR(ctx,holes) /\
   source_checkBlockClasses r env p(source_ctxParams ctx)ctors=INR(rd,classes) /\
   source_classesNfs r genEnv p tys tbl classes=INR generated /\ MEM major generated /\ ~(source_majorMember major=NONE) /\
   major=source_storedClassMajor g rd c /\ c<LENGTH(source_readClasses rd) /\
   source_storedClassData(APPEND blocks[current])g rd c=current /\
   source_lfpLparams current=source_blockLps p /\ LENGTH(source_lfpParams current)=source_bs_nP p /\
   rootPhi=Level_substFn phi(source_blockLps p)(MAP LParam(source_blockLps p)) /\
   initial=source_consValues(MAP(\a. interp S cval evalEnv(source_readAt(LENGTH(source_genPrefix g))a)phi
     (source_consValues prefix rho))(source_ctxParams ctx))initialBase ==>
   source_checkedClassTag S(LENGTH(source_readClasses rd))(source_storedClassData(APPEND blocks[current])g rd)
    (source_storedClassLevels(APPEND blocks[current])g rd phi)
    (source_storedClassParams S cval evalEnv phi rho prefix g rd)(source_storedClassMember(APPEND blocks[current])g rd)
    r genEnv p tys ctx[](MAP LParam(source_ctxLps ctx))(source_ctxParams ctx)(source_storedClassMajor g rd)
    current rootPhi initial(source_storedClassMember(APPEND blocks[current])g rd c)idx y(c_unionTagged(st_core S)c idx y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`genEnv:kenv`;`p:source_block_shape`;`source_ctxParams ctx`;
    `ctors:((constant_val#num)list)list`;`rd:source_class_read`;`classes:source_target_major list`;`tys:kexpr list`;
    `tbl:source_nest_ctor_nf list`;`generated:source_target_major list`;`major:source_target_major`]
    SOURCE_BLOCK_GENERATED_OWN_PREFIX) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPECL[`p:source_block_shape`;`cvs:constant_val list`;`find:kname->constant_info option`;`ctx:source_nest_ctx`;`holes:kexpr list`]
    SOURCE_BLOCK_SEED_PARAMETER_SHAPE) THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  ASSUME_TAC(REWRITE_RULE[ASSUME `source_ctxNumParams ctx=source_bs_nP p`]
   (ASSUME `LENGTH(source_ctxParams ctx)=source_ctxNumParams ctx`)) THEN
  SUBGOAL_THEN `source_majorArgs major=source_ctxParams ctx` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `source_majorArgs major=source_take(source_bs_nP p)(source_ctxParams ctx)`;
     GSYM(ASSUME `LENGTH(source_ctxParams ctx)=source_bs_nP p`)] THEN
    MP_TAC(ISPECL[`source_ctxParams ctx`;`[]:kexpr list`]SOURCE_TAKE_APPEND_PREFIX) THEN REWRITE_TAC[APPEND_NIL];ALL_TAC] THEN
  REWRITE_TAC[SOURCE_CHECKED_CLASS_TAG] THEN EXISTS_TAC `c:num` THEN CONJ_TAC THENL
   [REWRITE_TAC[SOURCE_CLASS_COMPATIBLE] THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN TRY REFL_TAC THENL
     [REWRITE_TAC[SOURCE_STORED_CLASS_LEVELS;
       ASSUME `source_storedClassData(APPEND blocks[current])g rd c=current`;
       ASSUME `source_lfpLparams current=source_blockLps p`;
       GSYM(ASSUME `major=source_storedClassMajor g rd c`);
       ASSUME `source_majorLevels major=MAP LParam(source_blockLps p)`;
       GSYM(ASSUME `rootPhi=Level_substFn phi(source_blockLps p)(MAP LParam(source_blockLps p))`)];
      REWRITE_TAC[SOURCE_LFP_SAME_PARAMETERS] THEN
      MAP_EVERY EXISTS_TAC[`MAP(\a. interp S cval evalEnv(source_readAt(LENGTH(source_genPrefix g))a)phi
        (source_consValues prefix rho))(source_ctxParams ctx)`;`\i:num. st_empty S`;`initialBase:num->V`] THEN
      REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[LENGTH_MAP];
        REWRITE_TAC[SOURCE_STORED_CLASS_PARAMS;GSYM(ASSUME `major=source_storedClassMajor g rd c`);
          ASSUME `source_majorArgs major=source_ctxParams ctx`];FIRST_ASSUM ACCEPT_TAC]];
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM(ASSUME `major=source_storedClassMajor g rd c`)] THEN
      MATCH_MP_TAC SOURCE_BLOCK_ROOT_CLASS_COMPARISON THEN
      MAP_EVERY EXISTS_TAC[`env:kenv`;`cvs:constant_val list`;`find:kname->constant_info option`;`holes:kexpr list`;
        `ctors:((constant_val#num)list)list`;`rd:source_class_read`;`classes:source_target_major list`;
        `tbl:source_nest_ctor_nf list`;`generated:source_target_major list`] THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;REFL_TAC]]);;
let source_block_ambient_root_checked_tag_theorems=["SOURCE_BLOCK_AMBIENT_ROOT_CHECKED_TAG",SOURCE_BLOCK_AMBIENT_ROOT_CHECKED_TAG];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE BLOCK AMBIENT ROOT CHECKED TAG VERIFIED] %s\n%!" name)source_block_ambient_root_checked_tag_theorems;;
