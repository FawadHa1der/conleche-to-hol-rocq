(* A fresh entry preserves every concrete historical recursor construction
   and all primitive interpretations; a new empty recursor needs no graph. *)
open Con_leche;;
open Nat_iota;;
open Eq_iota_reduction;;
open Source_nat_growth;;
open Source_declaration_checks;;
open Source_resolution_reading;;
open Source_resolution_syntax;;
open Source_generated_recursor_history;;
open Source_recursor_history_services;;
open Source_builtin_transfer;;
open Recursor_transfer;;
let SOURCE_RETAINED_NAMES_FRESH = prove
 (`!cval env ci value. Env_find env(ci_name ci)=NONE ==>
   source_retainedNames cval env(extend_cval(ci_name ci)value cval)
    (MK_env(CONS ci(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SOURCE_RETAINED_NAMES;SOURCE_RESOLVED] THEN
  X_GEN_TAC `n:kname` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(n=ci_name ci)` ASSUME_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  ASM_REWRITE_TAC[ENV_FIND;env_consts;find_const;extend_cval;EQ_SYM_EQ]);;
let SOURCE_RECURSOR_HISTORY_FRESH = prove
 (`!S cval env ci value. source_recursorHistoryState S cval env /\
   Env_find env(ci_name ci)=NONE /\
   (!cv mi rp rules. ci=CIRec cv mi rp rules ==> rules=[]) ==>
   source_recursorHistoryState S(extend_cval(ci_name ci)value cval)
    (MK_env(CONS ci(env_consts env))(env_tables env))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SOURCE_RECURSOR_HISTORY_STATE] THEN
  MAP_EVERY X_GEN_TAC[`c:kname`;`cv:constant_val`;`mi:num`;`rp:num`;`rules:rec_rule list`] THEN DISCH_TAC THEN
  ASM_CASES_TAC `c=ci_name ci` THENL
   [UNDISCH_TAC `Env_find(MK_env(CONS ci(env_consts env))(env_tables env))c=SOME(CIRec cv mi rp rules)` THEN
    ASM_REWRITE_TAC[ENV_FIND;env_consts;find_const;injectivity "option"] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `Env_find env c=SOME(CIRec cv mi rp rules)` ASSUME_TAC THENL
   [UNDISCH_TAC `Env_find(MK_env(CONS ci(env_consts env))(env_tables env))c=SOME(CIRec cv mi rp rules)` THEN
    ASM_REWRITE_TAC[ENV_FIND;env_consts;find_const;EQ_SYM_EQ];ALL_TAC] THEN
  MP_TAC(SPECL[`c:kname`;`cv:constant_val`;`mi:num`;`rp:num`;`rules:rec_rule list`]
    (REWRITE_RULE[SOURCE_RECURSOR_HISTORY_STATE](ASSUME `source_recursorHistoryState S cval env`))) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
   (DISJ_CASES_THEN2 STRIP_ASSUME_TAC(DISJ_CASES_THEN2 STRIP_ASSUME_TAC
    (DISJ_CASES_THEN2 STRIP_ASSUME_TAC(DISJ_CASES_THEN2 STRIP_ASSUME_TAC ASSUME_TAC))))) THENL
   [ASM_REWRITE_TAC[];
    ASM_MESON_TAC[NAT_INTERPRETATION_EXTEND];
    ASM_MESON_TAC[EQ_INTERPRETATION_EXTEND];
    MP_TAC(SPECL[`S:st_ops`;`env:kenv`;`cval:kname->(kname->num)->V`;`ci:constant_info`;`value:(kname->num)->V`]
      SOURCE_QUOT_INTERPRETATION_EXTEND) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_LOOKUP_GROWTH;SOURCE_LOOKUP_GROWTH_FRESH];
    ASM_MESON_TAC[SOURCE_QUOT_INTERPRETATION_EXTEND];
    REPEAT DISJ2_TAC THEN MATCH_MP_TAC SOURCE_GENERATED_RECURSOR_HISTORY_TRANSFER THEN
    MAP_EVERY EXISTS_TAC[`cval:kname->(kname->num)->V`;`env:kenv`] THEN
    ASM_SIMP_TAC[GRADED_TRANSFER_FRESH;SOURCE_RETAINED_NAMES_FRESH]]);;
let source_history_fresh_theorems=[
 "SOURCE_RETAINED_NAMES_FRESH",SOURCE_RETAINED_NAMES_FRESH;
 "SOURCE_RECURSOR_HISTORY_FRESH",SOURCE_RECURSOR_HISTORY_FRESH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE HISTORY FRESH VERIFIED] %s\n%!" name)source_history_fresh_theorems;;
