(* Accepted original declarations, class guards, and actual collection runs
   establish source generation closure. Normal-table closure is supplied by
   the retained positivity derivation; generated prefix scope is not assumed. *)
open Con_leche;;
open Source_generation_closed_inputs;;
open Source_generation_parameter_closure;;
let SOURCE_ACCEPTED_FORMER_COUNT = prove
 (`!r env p isRec out cvs p1. source_checkBlockInds r env p isRec=INR(out,cvs,p1) ==>
   LENGTH cvs=source_blockK p1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`p:source_block_shape`;`isRec:bool`;`out:kenv`;
    `cvs:constant_val list`;`p1:source_block_shape`]SOURCE_BLOCK_INDS_NAMES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `MAP cv_name cvs=source_memberNames p1` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(AP_TERM `LENGTH:kname list->num`(ASSUME `MAP cv_name cvs=source_memberNames p1`)) THEN
  REWRITE_TAC[SOURCE_BLOCK_MEMBER_NAMES;LENGTH_MAP;SOURCE_BLOCK_K]);;
let SOURCE_ACCEPTED_GENERATOR_CLOSED = prove
 (`!r env0 env1 env2 rawp p isRec cvs ctx holes ctors sortss rd initial ms table g tys.
   source_envScoped env0 /\
   source_checkBlockInds r env0 rawp isRec=INR(env1,cvs,p) /\
   source_blockNestCtx p cvs(Env_find env1)=INR(ctx,holes) /\
   source_checkBlockCtors r env1 env1 p(source_zip(source_bs_members p)cvs)=INR(ctors,sortss) /\
   env2=source_consBlockCtors(source_bs_nP p)ctors env1 /\
   source_checkBlockClasses r env1 p(source_ctxParams ctx)ctors=INR(rd,initial) /\
   source_classesNfs r env2 p(MAP cv_type cvs)table initial=INR ms /\
   source_classesCtors r env2 p(MAP cv_type cvs)rd ms 0 ms=INR(source_genCtors g) /\
   source_resultMapM(source_classFormerTy env2 cvs)ms=INR tys /\
   ALL(\e. source_bvarBound(source_nfType e)=0)table /\
   source_genClasses g=ms /\ source_genParams g=source_ctxParams ctx /\
   source_genSlots g=source_readSlots rd /\ source_genFormerTys g=tys ==>
   source_generationClosed g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_envScoped env1` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CHECK_BLOCK_INDS_DECL_SCOPE];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(ALL(\ca. source_closedWithParams(cv_lparams(FST ca))(cv_type(FST ca))))(ctors:((constant_val#num)list)list)` ASSUME_TAC THENL
   [MP_TAC(SPECL[`source_zip(source_bs_members p)(cvs:constant_val list)`;`r:source_calls`;`env1:kenv`;`env1:kenv`;`p:source_block_shape`;
     `(ctors:((constant_val#num)list)list,sortss:((klevel list)list)list)`]SOURCE_BLOCK_CTORS_DECL_SCOPE) THEN
    ASM_REWRITE_TAC[FST];ALL_TAC] THEN
  SUBGOAL_THEN `source_envScoped env2` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_INSTALL_BLOCK_CTORS_DECL_SCOPE THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(cvs:constant_val list)=source_blockK p /\ ALL(\cv. source_bvarBound(cv_type cv)=0)cvs` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_ACCEPTED_FORMER_COUNT;SOURCE_CHECKED_FORMERS_BVAR_CLOSED];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\e. source_bvarBound e=0)(source_ctxParams ctx) /\
   ALL(\e. source_bvarBound e=0)(MAP source_fvarTypeD(source_ctxParams ctx))` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_BLOCK_NEST_PARAMS_BVAR_CLOSED];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_classInputClosed(LENGTH(cvs:constant_val list)))initial` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_BLOCK_CLASS_INPUTS_CLOSED THEN MAP_EVERY EXISTS_TAC[
     `r:source_calls`;`env1:kenv`;`source_ctxParams ctx`;`ctors:((constant_val#num)list)list`;`rd:source_class_read`] THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `ALL(ALL(\ca. source_closedWithParams(cv_lparams(FST ca))(cv_type(FST ca))))(ctors:((constant_val#num)list)list)` THEN
    REWRITE_TAC[GSYM ALL_MEM;SOURCE_CLOSED_WITH_PARAMS] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_classInputClosed(LENGTH(cvs:constant_val list)))ms` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLASSES_NFS_INPUTS_CLOSED];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\e. source_bvarBound e=0)tys` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLASS_FORMER_TYPES_CLOSED];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\m. ALL(\e. source_bvarBound e=0)(source_majorArgs m))ms /\
    ALL(\m. ALL(\ca. source_bvarBound(cv_type(FST ca))=0)(source_majorCtors m))ms` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ALL(source_classInputClosed(LENGTH(cvs:constant_val list)))ms` THEN
    REWRITE_TAC[GSYM ALL_MEM;SOURCE_CLASS_INPUT_CLOSED] THEN MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(\m. ALL(\e. source_bvarBound(source_nfType e)=0)(source_majorNfs m))ms` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CLASSES_NFS_NORMALS_CLOSED];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(ALL(\x. source_bvarBound(source_ctorDeclared x)=0 /\ source_bvarBound(source_ctorWalked x)=0))(source_genCtors g)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLASSES_CTORS_TYPES_CLOSED THEN MAP_EVERY EXISTS_TAC[
      `ms:source_target_major list`;`r:source_calls`;`env2:kenv`;`p:source_block_shape`;`MAP cv_type cvs`;
      `rd:source_class_read`;`ms:source_target_major list`;`0`] THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_DEFAULT_CLASS_ARGS_CLOSED;SOURCE_DEFAULT_CLASS_NORMALS_CLOSED];ALL_TAC] THEN
  MATCH_MP_TAC SOURCE_GENERATION_CLOSED_INPUTS THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `LENGTH(tys:kexpr list)=LENGTH ms /\ LENGTH(ms:source_target_major list)=LENGTH initial /\
    LENGTH(initial:source_target_major list)=LENGTH(source_classes rd)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_RESULT_MAP_M_LENGTH;SOURCE_CLASSES_NFS_LENGTH;SOURCE_CHECK_BLOCK_CLASSES_LENGTH];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_CLASSES;SOURCE_READ_SLOTS]);;
let source_accepted_generation_closure_theorems=[
 "SOURCE_ACCEPTED_FORMER_COUNT",SOURCE_ACCEPTED_FORMER_COUNT;
 "SOURCE_ACCEPTED_GENERATOR_CLOSED",SOURCE_ACCEPTED_GENERATOR_CLOSED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE ACCEPTED GENERATION CLOSURE VERIFIED] %s\n%!" name)source_accepted_generation_closure_theorems;;
