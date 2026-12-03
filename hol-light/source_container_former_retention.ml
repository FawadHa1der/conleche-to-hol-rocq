(* Fresh temporary formers never change the filtered constructor input of
   an earlier container, including metadata names that were absent. *)
open Con_leche;;
open Source_nest_records;;
open Source_nest_syntax;;
open Source_nest_context;;
open Source_target_major;;
open Source_container_retained;;
open Source_former_fold;;
open Source_former_native_install;;
open Source_block_metadata;;
open Source_nat_growth;;
open Source_resolution_lookup_growth;;
let SOURCE_FORMER_CTOR_ENTRY_RETAINED = prove
 (`!env cv caps n ind. Env_find env(cv_name cv)=NONE ==>
   source_optionBind(Env_find(MK_env(CONS(CIIndAll cv caps)(env_consts env))(env_tables env))n)(source_nestCtorEntry ind)=
   source_optionBind(Env_find env n)(source_nestCtorEntry ind)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `n:kname=cv_name cv` THENL
   [ASM_REWRITE_TAC[ENV_FIND;env_consts;find_const;ci_name;toConstantVal] THEN
    REWRITE_TAC[GSYM ENV_FIND] THEN ASM_REWRITE_TAC[SOURCE_OPTION_BIND;SOURCE_NEST_CTOR_ENTRY];
    ASM_REWRITE_TAC[ENV_FIND;env_consts;find_const;ci_name;toConstantVal]]);;
let SOURCE_FORMER_TARGET_CONTAINER_RETAINED = prove
 (`!env cv caps ind former priorcaps. Env_find env(cv_name cv)=NONE /\
   Env_find env ind=SOME(CIIndAll former priorcaps) ==>
   source_targetCtorsOf(MK_env(CONS(CIIndAll cv caps)(env_consts env))(env_tables env))ind=
   source_targetCtorsOf env ind`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ind:kname=cv_name cv)` ASSUME_TAC THENL
   [ASM_MESON_TAC[distinctness "option"];ALL_TAC] THEN
  SUBGOAL_THEN `Env_find(MK_env(CONS(CIIndAll cv caps)(env_consts env))(env_tables env))ind=
    SOME(CIIndAll former priorcaps)` ASSUME_TAC THENL
   [REWRITE_TAC[ENV_FIND;env_consts;find_const;ci_name;toConstantVal] THEN ASM_REWRITE_TAC[GSYM ENV_FIND];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_TARGET_CTORS_OF;SOURCE_NEST_CONTAINER;SOURCE_CTXFIND;LET_DEF;LET_END_DEF] THEN
  SUBGOAL_THEN `source_filterMap(\n. source_optionBind(Env_find(MK_env(CONS(CIIndAll cv caps)(env_consts env))(env_tables env))n)(source_nestCtorEntry ind))(caps_ctors priorcaps)=
    source_filterMap(\n. source_optionBind(Env_find env n)(source_nestCtorEntry ind))(caps_ctors priorcaps)` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_FILTER_MAP_AGREE THEN ASM_SIMP_TAC[SOURCE_FORMER_CTOR_ENTRY_RETAINED];REWRITE_TAC[]]);;
let SOURCE_FORMERS_TARGET_CONTAINER_RETAINED = prove
 (`!cvs env p isRec i ind former caps. source_formersFresh env cvs /\
   Env_find env ind=SOME(CIIndAll former caps) ==>
   source_targetCtorsOf(source_consBlockInds p isRec cvs i env)ind=source_targetCtorsOf env ind`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_CONS_BLOCK_INDS];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `next=MK_env(CONS(CIIndAll h(source_blockCapsAt p i isRec))(env_consts env))(env_tables env)` THEN
  SUBGOAL_THEN `Env_find env(cv_name h)=NONE /\ source_formersFresh next t` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "next" THEN ASM_MESON_TAC[SOURCE_FORMERS_FRESH_STEP];ALL_TAC] THEN
  SUBGOAL_THEN `Env_find next ind=SOME(CIIndAll former caps)` ASSUME_TAC THENL
   [EXPAND_TAC "next" THEN
    SUBGOAL_THEN `~(ind:kname=cv_name h)` ASSUME_TAC THENL
     [ASM_MESON_TAC[distinctness "option"];REWRITE_TAC[ENV_FIND;env_consts;find_const;ci_name;toConstantVal] THEN ASM_REWRITE_TAC[GSYM ENV_FIND]];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`next:kenv`;`p:source_block_shape`;`isRec:bool`;`SUC i`;`ind:kname`;`former:constant_val`;`caps:ind_caps`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[SOURCE_CONS_BLOCK_INDS] THEN
  ONCE_REWRITE_TAC[ASSUME `MK_env(CONS(CIIndAll h(source_blockCapsAt p i isRec))(env_consts env))(env_tables env)=next`] THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "next" THEN
  MATCH_MP_TAC SOURCE_FORMER_TARGET_CONTAINER_RETAINED THEN
  MAP_EVERY EXISTS_TAC[`former:constant_val`;`caps:ind_caps`] THEN ASM_REWRITE_TAC[]);;
let source_container_former_retention_theorems=[
 "SOURCE_FORMER_CTOR_ENTRY_RETAINED",SOURCE_FORMER_CTOR_ENTRY_RETAINED;
 "SOURCE_FORMER_TARGET_CONTAINER_RETAINED",SOURCE_FORMER_TARGET_CONTAINER_RETAINED;
 "SOURCE_FORMERS_TARGET_CONTAINER_RETAINED",SOURCE_FORMERS_TARGET_CONTAINER_RETAINED];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CONTAINER FORMER RETENTION VERIFIED] %s\n%!" name)source_container_former_retention_theorems;;
