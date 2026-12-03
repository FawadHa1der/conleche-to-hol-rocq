(* Runtime stored comparands use only declaration-checked reading scope;
   erased variable annotations impose no extra universe support premise. *)
open Con_leche;;
open Source_scoped_pin_reading;;
open Source_rule_scope;;
open Source_rec_store;;
let SOURCE_STORED_SCOPED_FIRE_READING = prove
 (`!S cval env phi rho find cv rp m rhss rl us ctorLps args d.
   source_majorMember m=NONE /\ MEM rl(source_tgtStoredRules find cv rp m rhss) /\
   rp<=LENGTH args /\ LENGTH us=LENGTH(cv_lparams cv) /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)args /\
   ALL(\e. source_fvarRange e<=rp /\ source_bvarBound e=0 /\ source_exprParams(cv_lparams cv)(source_readAt 0 e))(source_majorArgs m) ==>
   FST(source_recFireComparands rl(cv_lparams cv)us ctorLps args rp)=MAP(uc_subst(cv_lparams cv)us)(source_majorLevels m) /\
   MAP(\a. interp S cval env(source_readAt d a)phi rho)(SND(source_recFireComparands rl(cv_lparams cv)us ctorLps args rp))=
    MAP(\e. interp S cval env(source_readAt rp e)(Level_substFn phi(cv_lparams cv)us)
      (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_take rp args))rho))(source_majorArgs m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rr_fire rl=source_auxRuleFire m rp` ASSUME_TAC THENL
   [MP_TAC(SPECL[`find:kname->constant_info option`;`cv:constant_val`;`rp:num`;`m:source_target_major`;`rhss:kexpr list`]
      SOURCE_TGT_STORED_NESTED_FIRE) THEN
    ASM_REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC `rl:rec_rule`) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_REC_FIRE_COMPARANDS;SOURCE_AUX_RULE_FIRE;FST;SND;GSYM MAP_o;o_DEF] THEN
  MATCH_MP_TAC MAP_EQ THEN BETA_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN
  MATCH_MP_TAC SOURCE_SCOPED_PIN_READING THEN
  ASM_MESON_TAC[ALL_MEM;SOURCE_RULE_TAKE_LENGTH;RULE_ALL_TAKE_DROP]);;
let SOURCE_STORED_SCOPED_FIRE_GRADED = prove
 (`!S cval env phi rho find cv rp m rhss rl us ctorLps args d.
   source_majorMember m=NONE /\ MEM rl(source_tgtStoredRules find cv rp m rhss) /\
   rp<=LENGTH args /\ LENGTH us=LENGTH(cv_lparams cv) /\
   ALL(\a. source_fvarRange a<=d /\ source_bvarBound a=0)args /\
   ALL(\a. GradedDenoted S cval env(source_readAt d a)phi rho)args /\
   ALL(\e. source_fvarRange e<=rp /\ source_bvarBound e=0 /\ source_exprParams(cv_lparams cv)(source_readAt 0 e))(source_majorArgs m) /\
   ALL(\e. GradedDenoted S cval env(source_readAt rp e)(Level_substFn phi(cv_lparams cv)us)
      (source_consValues(MAP(\a. interp S cval env(source_readAt d a)phi rho)(rule_take rp args))rho))(source_majorArgs m) ==>
   ALL(\a. GradedDenoted S cval env(source_readAt d a)phi rho)
    (SND(source_recFireComparands rl(cv_lparams cv)us ctorLps args rp))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rr_fire rl=source_auxRuleFire m rp` ASSUME_TAC THENL
   [MP_TAC(SPECL[`find:kname->constant_info option`;`cv:constant_val`;`rp:num`;`m:source_target_major`;`rhss:kexpr list`]
      SOURCE_TGT_STORED_NESTED_FIRE) THEN
    ASM_REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC `rl:rec_rule`) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_REC_FIRE_COMPARANDS;SOURCE_AUX_RULE_FIRE;FST;SND;ALL_MAP;o_DEF] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN BETA_TAC THEN X_GEN_TAC `e:kexpr` THEN DISCH_TAC THEN
  MP_TAC(SPECL[`e:kexpr`;`rp:num`;`cv_lparams cv`;`us:klevel list`;`rule_take rp(args:kexpr list)`;
    `d:num`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`rho:num->V`]
    SOURCE_SCOPED_PIN_GRADED) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SOURCE_RULE_TAKE_LENGTH] THEN ASM_MESON_TAC[ALL_MEM;RULE_ALL_TAKE_DROP];
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_MESON_TAC[ALL_MEM]]);;
let source_scoped_fire_comparands_theorems=["SOURCE_STORED_SCOPED_FIRE_READING",SOURCE_STORED_SCOPED_FIRE_READING;
 "SOURCE_STORED_SCOPED_FIRE_GRADED",SOURCE_STORED_SCOPED_FIRE_GRADED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE SCOPED FIRE COMPARANDS VERIFIED] %s\n%!" name)source_scoped_fire_comparands_theorems;;
