(* The checked generated signature contains its actual major application,
   so declaration checking supplies its universe-parameter support. *)
open Con_leche;;
open Source_reading_level_support;;
open Source_rec_typecheck;;
open Source_motive_depth;;
open Source_fire_runtime_levels;;
let SOURCE_GENERATED_MAJOR_LEVEL_PARAMS = prove
 (`!g c ty ks. source_classGenRecTy g c=SOME ty /\ source_exprParams ks ty ==>
   ALL(source_levelParams ks)(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)) /\
   ALL(\e. source_exprParams ks(source_readAt 0 e))(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_exprParams ks(source_readAt 0 ty)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_READ_AT] THEN MATCH_MP_TAC SOURCE_PARAMS_READING THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`ty:kexpr`]SOURCE_GEN_REC_TY_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `fvs:kexpr list`(X_CHOOSE_THEN `major:kexpr` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_exprParams ks(source_readAt 0 major)` ASSUME_TAC THENL
   [UNDISCH_TAC `source_exprParams ks(source_readAt 0 ty)` THEN
    ASM_REWRITE_TAC[SOURCE_PARAMS_READING_TELESCOPE;ALL_APPEND;ALL] THEN MESON_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`g:source_class_gen`;`c:num`;`LENGTH(source_genPrefix g)`;`fvs:kexpr list`;`major:kexpr`]
    SOURCE_GEN_MAJOR_PARTS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `tail:kexpr`(X_CHOOSE_THEN `body:kexpr` STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC `source_exprParams ks(source_readAt 0 major)` THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[SOURCE_PARAMS_READING_APPS] THEN
  REWRITE_TAC[SOURCE_READ_AT;SOURCE_CLOSEN;SOURCE_EXPR_PARAMS;ALL_APPEND] THEN MESON_TAC[]);;
let SOURCE_CHECKED_MAJOR_LEVEL_PARAMS = prove
 (`!r env g k rc incoming c cv. source_classRecTyOk r env g k rc incoming c=INR cv ==>
   ALL(source_levelParams(cv_lparams cv))(source_majorLevels(source_getDefault(source_genClasses g)c source_defaultMajor)) /\
   ALL(\e. source_exprParams(cv_lparams cv)(source_readAt 0 e))(source_majorArgs(source_getDefault(source_genClasses g)c source_defaultMajor))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`r:source_calls`;`env:kenv`;`g:source_class_gen`;`k:num`;`rc:source_rec_shape`;
    `incoming:constant_val`;`c:num`;`cv:constant_val`]SOURCE_CLASS_REC_TY_GENERATED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_GENERATED_MAJOR_LEVEL_PARAMS THEN EXISTS_TAC `cv_type cv` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_CLASS_CONST_RUN]);;
let SOURCE_CHECKED_NESTED_FIRE_LEVELS = prove
 (`!phi mode r env d cv mI rp rl cvj us usj args margs cmp find m rhss cr cenv g k rc incoming c.
   source_classRecTyOk cr cenv g k rc incoming c=INR cv /\
   m=source_getDefault(source_genClasses g)c source_defaultMajor /\
   source_majorMember m=NONE /\ MEM rl(source_tgtStoredRules find cv rp m rhss) /\ LENGTH us=LENGTH(cv_lparams cv) /\
   cmp=source_recFireComparands rl(cv_lparams cv)us(cv_lparams cvj)args rp /\
   source_verifiedChecks mode /\ source_iotaCase3 env rl cvj(FST cmp) /\
   source_fireCheck mode r env d cv mI rp rl cvj us usj args margs=INR T ==>
   Level_substFn phi(cv_lparams cvj)usj=
    Level_substFn(Level_substFn phi(cv_lparams cv)us)(cv_lparams cvj)(source_majorLevels m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC SOURCE_STORED_NESTED_FIRE_LEVELS THEN
  MAP_EVERY EXISTS_TAC[`mode:source_mode`;`r:source_calls`;`env:kenv`;`d:num`;`mI:num`;`rp:num`;`rl:rec_rule`;
    `args:kexpr list`;`margs:kexpr list`;`cmp:klevel list#kexpr list`;`find:kname->constant_info option`;`rhss:kexpr list`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL[`cr:source_calls`;`cenv:kenv`;`g:source_class_gen`;`k:num`;`rc:source_rec_shape`;
    `incoming:constant_val`;`c:num`;`cv:constant_val`]SOURCE_CHECKED_MAJOR_LEVEL_PARAMS) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;
let source_checked_major_level_support_theorems=[
 "SOURCE_GENERATED_MAJOR_LEVEL_PARAMS",SOURCE_GENERATED_MAJOR_LEVEL_PARAMS;
 "SOURCE_CHECKED_MAJOR_LEVEL_PARAMS",SOURCE_CHECKED_MAJOR_LEVEL_PARAMS;
 "SOURCE_CHECKED_NESTED_FIRE_LEVELS",SOURCE_CHECKED_NESTED_FIRE_LEVELS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CHECKED MAJOR LEVEL SUPPORT VERIFIED] %s\n%!" name)source_checked_major_level_support_theorems;;
