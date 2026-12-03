(* Fresh ordinary declarations and recursors neither create former lookups
   nor alter the source's filtered constructor input for earlier formers. *)
open Con_leche;;
open Source_nest_syntax;;
open Source_nest_context;;
open Source_nest_records;;
open Source_container_retained;;
open Source_target_major;;
open Source_positivity_expansion_scope;;
let SOURCE_NONCTOR_ENTRY_NONE = prove
 (`!ci ind. ~(?cv np nf. ci=CICtor cv np nf) ==> source_nestCtorEntry ind ci=NONE`,
  MATCH_MP_TAC constant_info_INDUCT THEN REWRITE_TAC[SOURCE_NEST_CTOR_ENTRY;distinctness "constant_info";
   injectivity "constant_info"] THEN MESON_TAC[]);;
let SOURCE_FRESH_IGNORED_CONTAINER_ENTRY = prove
 (`!env ci n ind. Env_find env(ci_name ci)=NONE /\ source_nestCtorEntry ind ci=NONE ==>
   source_optionBind(Env_find(MK_env(CONS ci(env_consts env))(env_tables env))n)(source_nestCtorEntry ind)=
   source_optionBind(Env_find env n)(source_nestCtorEntry ind)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `n:kname=ci_name ci` THENL
   [ASM_REWRITE_TAC[ENV_FIND;env_consts;find_const] THEN REWRITE_TAC[GSYM ENV_FIND] THEN
    ASM_REWRITE_TAC[SOURCE_OPTION_BIND];
    ASM_REWRITE_TAC[ENV_FIND;env_consts;find_const]]);;
let SOURCE_FRESH_IGNORED_CONTAINER_LOOKUP = prove
 (`!env ci ind cv caps. Env_find env(ci_name ci)=NONE /\ source_nestCtorEntry ind ci=NONE /\
   Env_find env ind=SOME(CIIndAll cv caps) ==>
   source_targetCtorsOf(MK_env(CONS ci(env_consts env))(env_tables env))ind=source_targetCtorsOf env ind`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ind:kname=ci_name ci)` ASSUME_TAC THENL
   [ASM_MESON_TAC[distinctness "option"];ALL_TAC] THEN
  SUBGOAL_THEN `Env_find(MK_env(CONS ci(env_consts env))(env_tables env))ind=SOME(CIIndAll cv caps)` ASSUME_TAC THENL
   [REWRITE_TAC[ENV_FIND;env_consts;find_const] THEN ASM_REWRITE_TAC[GSYM ENV_FIND];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_TARGET_CTORS_OF;SOURCE_NEST_CONTAINER;SOURCE_CTXFIND;LET_DEF;LET_END_DEF] THEN
  SUBGOAL_THEN `source_filterMap(\n. source_optionBind(Env_find(MK_env(CONS ci(env_consts env))(env_tables env))n)(source_nestCtorEntry ind))(caps_ctors caps)=
    source_filterMap(\n. source_optionBind(Env_find env n)(source_nestCtorEntry ind))(caps_ctors caps)` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_FILTER_MAP_AGREE THEN ASM_SIMP_TAC[SOURCE_FRESH_IGNORED_CONTAINER_ENTRY];REWRITE_TAC[]]);;
let SOURCE_NONFORMER_LOOKUP_REFLECT = prove
 (`!env ci n cv caps. ~(?former meta. ci=CIIndAll former meta) /\
   Env_find(MK_env(CONS ci(env_consts env))(env_tables env))n=SOME(CIIndAll cv caps) ==>
   Env_find env n=SOME(CIIndAll cv caps)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ENV_FIND;env_consts;find_const] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[injectivity "option"] THEN MESON_TAC[]);;
let SOURCE_NONCONTAINER_EXPANSION_SCOPE = prove
 (`!env ci blocks roots. source_posExpansionScope env blocks roots /\ Env_find env(ci_name ci)=NONE /\
   ~(?cv caps. ci=CIIndAll cv caps) /\ ~(?cv np nf. ci=CICtor cv np nf) ==>
   source_posExpansionScope(MK_env(CONS ci(env_consts env))(env_tables env))blocks roots`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_POS_EXPANSION_SCOPE] THEN
  MAP_EVERY X_GEN_TAC[`n:kname`;`cv:constant_val`;`caps:ind_caps`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `Env_find env n=SOME(CIIndAll cv caps)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NONFORMER_LOOKUP_REFLECT THEN EXISTS_TAC `ci:constant_info` THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL[`n:kname`;`cv:constant_val`;`caps:ind_caps`]
   (REWRITE_RULE[SOURCE_POS_EXPANSION_SCOPE](ASSUME `source_posExpansionScope env blocks roots`))) THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP th(ASSUME `Env_find env n=SOME(CIIndAll cv caps)`))) THEN
  DISCH_THEN(DISJ_CASES_THEN2 (fun th -> DISJ1_TAC THEN ACCEPT_TAC th)
   (DISJ_CASES_THEN2 (fun th -> DISJ2_TAC THEN DISJ1_TAC THEN ACCEPT_TAC th)
    (CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `cs:(constant_val#num)list` ASSUME_TAC)))) THEN
  DISJ2_TAC THEN DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `cs:(constant_val#num)list` THEN
  MP_TAC(SPECL[`env:kenv`;`ci:constant_info`;`n:kname`;`cv:constant_val`;`caps:ind_caps`]
    SOURCE_FRESH_IGNORED_CONTAINER_LOOKUP) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SOURCE_NONCTOR_ENTRY_NONE THEN ASM_REWRITE_TAC[];
    DISCH_THEN(fun th -> REWRITE_TAC[th] THEN ACCEPT_TAC(ASSUME `source_targetCtorsOf env n=SOME(0,cs)`))]);;
let source_noncontainer_retention_theorems=[
 "SOURCE_NONCTOR_ENTRY_NONE",SOURCE_NONCTOR_ENTRY_NONE;
 "SOURCE_FRESH_IGNORED_CONTAINER_ENTRY",SOURCE_FRESH_IGNORED_CONTAINER_ENTRY;
 "SOURCE_FRESH_IGNORED_CONTAINER_LOOKUP",SOURCE_FRESH_IGNORED_CONTAINER_LOOKUP;
 "SOURCE_NONFORMER_LOOKUP_REFLECT",SOURCE_NONFORMER_LOOKUP_REFLECT;
 "SOURCE_NONCONTAINER_EXPANSION_SCOPE",SOURCE_NONCONTAINER_EXPANSION_SCOPE];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NONCONTAINER RETENTION VERIFIED] %s\n%!" name)source_noncontainer_retention_theorems;;
