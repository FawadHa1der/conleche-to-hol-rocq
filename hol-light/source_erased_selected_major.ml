(* Combine the executed class/seed guards with exact stored-datum
   selection.  The erased large-elimination case reaches the current
   accepted member and its original constructor row. *)
open Con_leche;;
open Source_recorded_major_levels;;
open Source_recorded_own_major;;
open Source_erased_class_own;;
let SOURCE_ERASED_SELECTED_MAJOR = prove
 (`!S cval blocks r fe p isRec q ctx holes iws outs current D m genEnv np tys g major cv caps nested block result phi.
   source_lfpFormerRecords S(source_flattenEnv fe)cval blocks /\
   source_checkBlockPass r fe p isRec=INR q /\ source_nameNodup(source_memberNames p) /\
   source_blockNestCtx(source_passShape q)(source_passFormers q)
    (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,holes) /\
   current=source_recordedLfpData S cval(source_flattenEnv fe)ctx iws(source_passShape q)outs /\
   D=source_storedDatum(APPEND blocks[current])(source_majorInd major) /\ m=source_lfpMember D(source_majorInd major) /\
   genEnv=source_consBlockCtors np(source_passCtors q)(source_flattenEnv(source_passEnv q)) /\
   source_classesNfs r genEnv(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   MEM major(source_genClasses g) /\ source_lfpFormerEntry D genEnv m(source_majorInd major)cv caps /\
   LENGTH(source_majorArgs major)=LENGTH(source_lfpParams D) /\ cv_lparams cv=source_lfpLparams D /\
   source_genRecCheck r genEnv(source_passShape q)nested(source_passParams q)(source_passTable q)
    (source_passReading q)(source_passClasses q)(source_passFormers q)block=INR result /\
   source_genElim g=source_structElimLevel(source_bs_elim(source_passShape q))(source_bs_large(source_passShape q)) /\
   ~(Level_eval phi(source_genElim g)=0) /\
   source_lfpLevel D(Level_substFn phi(source_lfpLparams D)(source_majorLevels major))=0 ==>
   source_majorMember major=SOME m /\ D=current /\ m<LENGTH(source_ctxNames ctx) /\
   source_majorCtors major=source_ms_ctors(source_blockMemberAt(source_passShape q)m) /\
   source_majorLevels major=MAP LParam(source_lfpLparams D) /\
   Level_eval phi(source_bs_resSort(source_passShape q))=0 /\ source_bs_large(source_passShape q) /\
   (source_numCtorsOf(source_bs_members(source_passShape q))=0 \/ source_numCtorsOf(source_bs_members(source_passShape q))=1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_majorCtorSource(source_flattenEnv(source_passEnv q))(source_passShape q)(source_passCtors q)major /\
    source_majorArityRun(source_flattenEnv(source_passEnv q))(source_passShape q)major` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
      `genEnv:kenv`;`tys:kexpr list`;`source_genClasses g`]SOURCE_BLOCK_PASS_CTOR_SOURCE) THEN
    MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
      `genEnv:kenv`;`tys:kexpr list`;`source_genClasses g`]SOURCE_PASS_CLASSES_ARITY_RUN) THEN
    ASM_REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_lfpFormerEntry D(source_flattenEnv(source_passEnv q))m(source_majorInd major)cv caps` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_PASS_FORMER_ENTRY_BEFORE THEN
    MAP_EVERY EXISTS_TAC[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`np:num`] THEN
    ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_ctxFind ctx=Env_find(source_flattenEnv(source_passEnv q)) /\
    source_ctxSort ctx=source_bs_resSort(source_passShape q)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `source_blockNestCtx(source_passShape q)(source_passFormers q)
      (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,holes)` THEN
    REWRITE_TAC[SOURCE_BLOCK_NEST_CONTEXT_RUN] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[SOURCE_CTXFIND;SOURCE_CTXSORT];ALL_TAC] THEN
  SUBGOAL_THEN `~(source_majorMember major=NONE)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ERASED_GENERATED_CLASS_OWN THEN MAP_EVERY EXISTS_TAC
     [`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`;
      `ctx:source_nest_ctx`;`holes:kexpr list`;`genEnv:kenv`;`tys:kexpr list`;`g:source_class_gen`;
      `D:source_lfp_datum`;`m:num`;`cv:constant_val`;`caps:ind_caps`;`nested:bool`;`block:constant_info list`;
      `result:(constant_val#source_target_major#kexpr list)list`;`phi:kname->num`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `?i. source_majorMember major=SOME i` (X_CHOOSE_TAC `i:num`) THENL
   [ASM_MESON_TAC[cases "option"];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;`q:source_block_pass`]
    SOURCE_BLOCK_PASS_CTOR_RUN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `before:kenv` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`source_flattenEnv fe`;`blocks:source_lfp_datum list`;
    `r:source_calls`;`p:source_block_shape`;`isRec:bool`;`before:kenv`;`source_passFormers q`;`source_passShape q`;
    `ctx:source_nest_ctx`;`holes:kexpr list`;`iws:(kname->num)->num->num`;`outs:((source_nest_kind list#kexpr)list)list`;
    `current:source_lfp_datum`;`source_passCtors q`;`source_passSorts q`;`major:source_target_major`;`i:num`]
    SOURCE_RECORDED_OWN_MAJOR) THEN ANTS_TAC THENL [ASM_MESON_TAC[];STRIP_TAC] THEN
  SUBGOAL_THEN `(D:source_lfp_datum)=current /\ (m:num)=i` STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`source_flattenEnv fe`;`ctx:source_nest_ctx`;
    `iws:(kname->num)->num->num`;`source_passShape q`;`outs:((source_nest_kind list#kexpr)list)list`;`D:source_lfp_datum`;
    `source_passFormers q`;`holes:kexpr list`;`source_flattenEnv(source_passEnv q)`;`major:source_target_major`;
    `i:num`;`m:num`;`cv:constant_val`;`caps:ind_caps`;`phi:kname->num`]SOURCE_RECORDED_OWN_MAJOR_LEVELS) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[];STRIP_TAC] THEN
  SUBGOAL_THEN `Level_eval phi(source_bs_resSort(source_passShape q))=0` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`r:source_calls`;`genEnv:kenv`;`source_passShape q`;`nested:bool`;`source_passParams q`;
    `source_passTable q`;`source_passReading q`;`source_passClasses q`;`source_passFormers q`;`block:constant_info list`;
    `result:(constant_val#source_target_major#kexpr list)list`;`g:source_class_gen`;`phi:kname->num`]SOURCE_GENERATOR_ZERO_SORT_GUARDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[];DISCH_TAC] THEN
  ASM_MESON_TAC[SOURCE_NONZERO_GENERATED_ELIM_LARGE]);;
let source_erased_selected_major_theorems=["SOURCE_ERASED_SELECTED_MAJOR",SOURCE_ERASED_SELECTED_MAJOR];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ERASED SELECTED MAJOR VERIFIED] %s\n%!" name)source_erased_selected_major_theorems;;
