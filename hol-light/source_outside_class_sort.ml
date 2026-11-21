(* Outside classes retain the real seed universe check, including cache
   hits.  Its stored source sort therefore agrees with the root sort. *)
open Con_leche;;
open Source_class_seed_instances;;
open Source_container_instance_sort;;
let SOURCE_PASS_OUTSIDE_SEED_RUN = prove
 (`!r fe p isRec q ctx holes genEnv tys ms major.
   source_checkBlockPass r fe p isRec=INR q /\
   source_blockNestCtx(source_passShape q)(source_passFormers q)
     (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,holes) /\
   source_classesNfs r genEnv(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR ms /\
   MEM major ms /\ source_majorMember major=NONE ==>
   ?iq:num#kexpr. source_nestInstType ctx(source_hiAt ctx 0)
    (FST(source_nestSeedOf ctx holes(source_majorInd major)(source_majorLevels major)
     (source_majorArgs major)(source_majorNumParams major)))=INR iq`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;
    `q:source_block_pass`]SOURCE_BLOCK_PASS_SEED_WITNESSES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `ctx':source_nest_ctx`
    (X_CHOOSE_THEN `holes':kexpr list`(X_CHOOSE_THEN `before:source_nest_state`
     (X_CHOOSE_THEN `after:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `(ctx':source_nest_ctx)=ctx /\ (holes':kexpr list)=holes` (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [ASM_MESON_TAC[injectivity "sum";PAIR_EQ];ALL_TAC] THEN
  SUBGOAL_THEN `source_classSeeds ctx holes ms=source_classSeeds ctx holes(source_passClasses q)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CLASSES_NFS_SEEDS THEN MAP_EVERY EXISTS_TAC
     [`r:source_calls`;`genEnv:kenv`;`source_passShape q`;`tys:kexpr list`;`source_passTable q`] THEN
    ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `MEM(source_nestSeedOf ctx holes(source_majorInd major)(source_majorLevels major)
     (source_majorArgs major)(source_majorNumParams major))(source_classSeeds ctx holes(source_passClasses q))`
     ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_OUTSIDE_MAJOR_SEED_MEMBER];ALL_TAC] THEN
  MP_TAC(SPECL[`source_classSeeds ctx holes(source_passClasses q)`;`r:source_calls`;
    `source_flattenEnv(source_passEnv q)`;`ctx:source_nest_ctx`;`before:source_nest_state`;
    `after:source_nest_state`]SOURCE_NEST_SEEDS_INSTANCES) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;
let SOURCE_PASS_OUTSIDE_CLASS_SORT = prove
 (`!r fe p isRec q ctx holes genEnv tys ms major D m cv caps.
   source_checkBlockPass r fe p isRec=INR q /\
   source_blockNestCtx(source_passShape q)(source_passFormers q)
    (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,holes) /\
   source_classesNfs r genEnv(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR ms /\
   MEM major ms /\ source_majorMember major=NONE /\
   source_lfpFormerEntry D(source_flattenEnv(source_passEnv q))m(source_majorInd major)cv caps /\
   source_ctxFind ctx=Env_find(source_flattenEnv(source_passEnv q)) /\
   LENGTH(source_majorArgs major)=LENGTH(source_lfpParams D) /\ cv_lparams cv=source_lfpLparams D ==>
   !phi. source_lfpLevel D(Level_substFn phi(source_lfpLparams D)(source_majorLevels major))=
     Level_eval phi(source_ctxSort ctx)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;
    `q:source_block_pass`;`ctx:source_nest_ctx`;`holes:kexpr list`;`genEnv:kenv`;
    `tys:kexpr list`;`ms:source_target_major list`;`major:source_target_major`]SOURCE_PASS_OUTSIDE_SEED_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `iq:num#kexpr` ASSUME_TAC) THEN
  MP_TAC(SPECL[`D:source_lfp_datum`;`m:num`;`source_majorInd major`;`cv:constant_val`;`caps:ind_caps`;
    `ctx:source_nest_ctx`;`source_flattenEnv(source_passEnv q)`;`source_hiAt ctx 0`;
    `source_majorLevels major`;
    `source_keyArgs(FST(source_nestSeedOf ctx holes(source_majorInd major)(source_majorLevels major)(source_majorArgs major)(source_majorNumParams major)))`;
    `FST(iq:num#kexpr)`;`SND(iq:num#kexpr)`]SOURCE_LFP_INSTANCE_SORT) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_NEST_SEED_OF;FST]) THEN
  ASM_REWRITE_TAC[SOURCE_NEST_SEED_OF;FST;SOURCE_KEYARGS;LENGTH_MAP;PAIR]);;
let source_outside_class_sort_theorems=[
 "SOURCE_PASS_OUTSIDE_SEED_RUN",SOURCE_PASS_OUTSIDE_SEED_RUN;
 "SOURCE_PASS_OUTSIDE_CLASS_SORT",SOURCE_PASS_OUTSIDE_CLASS_SORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE OUTSIDE CLASS SORT VERIFIED] %s\n%!" name)source_outside_class_sort_theorems;;
