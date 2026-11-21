(* A source-erased class admitted to a large generated eliminator must
   be a current-block class. Outside classes are excluded by their actual
   seed instance check followed by the actual generator guard. *)
open Con_leche;;
open Source_outside_class_sort;;
open Source_generator_erased_guards;;
let SOURCE_ERASED_GENERATED_CLASS_OWN = prove
 (`!r fe p isRec q ctx holes genEnv tys g major D m cv caps nested block out phi.
   source_checkBlockPass r fe p isRec=INR q /\
   source_blockNestCtx(source_passShape q)(source_passFormers q)
    (Env_find(source_flattenEnv(source_passEnv q)))=INR(ctx,holes) /\
   source_classesNfs r genEnv(source_passShape q)tys(source_passTable q)(source_passClasses q)=INR(source_genClasses g) /\
   MEM major(source_genClasses g) /\
   source_lfpFormerEntry D(source_flattenEnv(source_passEnv q))m(source_majorInd major)cv caps /\
   source_ctxFind ctx=Env_find(source_flattenEnv(source_passEnv q)) /\
   source_ctxSort ctx=source_bs_resSort(source_passShape q) /\
   LENGTH(source_majorArgs major)=LENGTH(source_lfpParams D) /\ cv_lparams cv=source_lfpLparams D /\
   source_genRecCheck r genEnv(source_passShape q)nested(source_passParams q)(source_passTable q)
    (source_passReading q)(source_passClasses q)(source_passFormers q)block=INR out /\
   source_genElim g=source_structElimLevel(source_bs_elim(source_passShape q))(source_bs_large(source_passShape q)) /\
   ~(Level_eval phi(source_genElim g)=0) /\
   source_lfpLevel D(Level_substFn phi(source_lfpLparams D)(source_majorLevels major))=0 ==>
   ~(source_majorMember major=NONE)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`fe:source_full_env`;`p:source_block_shape`;`isRec:bool`;
    `q:source_block_pass`;`ctx:source_nest_ctx`;`holes:kexpr list`;`genEnv:kenv`;`tys:kexpr list`;
    `source_genClasses g`;`major:source_target_major`;`D:source_lfp_datum`;`m:num`;
    `cv:constant_val`;`caps:ind_caps`]SOURCE_PASS_OUTSIDE_CLASS_SORT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `phi:kname->num`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`genEnv:kenv`;`source_passShape q`;`nested:bool`;
    `source_passParams q`;`source_passTable q`;`source_passReading q`;`source_passClasses q`;
    `source_passFormers q`;`block:constant_info list`;`out:(constant_val#source_target_major#kexpr list)list`;`g:source_class_gen`;
    `phi:kname->num`]SOURCE_GENERATOR_ZERO_SORT_GUARDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  MP_TAC(SPECL[`source_passClasses q`;`r:source_calls`;`genEnv:kenv`;`source_passShape q`;
    `tys:kexpr list`;`source_passTable q`;`source_genClasses g`]SOURCE_CLASSES_NFS_MEMBERS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `MEM (NONE:num option)(MAP source_majorMember(source_passClasses q))` ASSUME_TAC THENL
   [ASM_MESON_TAC[MEM_MAP];ALL_TAC] THEN
  UNDISCH_TAC `ALL(\m. ~(source_majorMember m=NONE))(source_passClasses q)` THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[MEM_MAP]);;
let source_erased_class_own_theorems=["SOURCE_ERASED_GENERATED_CLASS_OWN",SOURCE_ERASED_GENERATED_CLASS_OWN];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE ERASED CLASS OWN VERIFIED] %s\n%!" name)source_erased_class_own_theorems;;
