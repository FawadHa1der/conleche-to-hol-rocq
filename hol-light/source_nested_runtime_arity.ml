(* The actual case-3 universe-list comparison enforces the nested
   constructor's level arity; no separate runtime arity oracle is used. *)
open Con_leche;;
open Source_fire_runtime_levels;;
let SOURCE_NESTED_FIRE_LEVEL_ARITY = prove
 (`!mode r env d cv mI rp rl cvj us usj args margs cmp find m rhss.
   source_majorMember m=NONE /\ MEM rl(source_tgtStoredRules find cv rp m rhss) /\
   LENGTH(source_majorLevels m)=LENGTH(cv_lparams cvj) /\
   cmp=source_recFireComparands rl(cv_lparams cv)us(cv_lparams cvj)args rp /\
   source_verifiedChecks mode /\ source_iotaCase3 env rl cvj(FST cmp) /\
   source_fireCheck mode r env d cv mI rp rl cvj us usj args margs=INR T ==>
   LENGTH usj=LENGTH(cv_lparams cvj)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `rr_fire rl=source_auxRuleFire m rp` ASSUME_TAC THENL
   [MP_TAC(SPECL[`find:kname->constant_info option`;`cv:constant_val`;`rp:num`;`m:source_target_major`;`rhss:kexpr list`]
      SOURCE_TGT_STORED_NESTED_FIRE) THEN
    ASM_REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC `rl:rec_rule`) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  MP_TAC(SPECL(List.map(vsubst[`rp:num`,`rP:num`])(fst(strip_forall(concl SOURCE_FIRE_CHECK_CASE3_SUCCESS))))SOURCE_FIRE_CHECK_CASE3_SUCCESS) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;STRIP_TAC] THEN
  MP_TAC(SPEC `\p:kname. 0`(MATCH_MP Level_compare.UC_EQUIVLIST_SOUND(ASSUME `uc_equivList usj(FST(cmp:klevel list#kexpr list))=SOME T`))) THEN
  DISCH_THEN(MP_TAC o AP_TERM `LENGTH:num list->num`) THEN
  REWRITE_TAC[LENGTH_MAP] THEN ASM_REWRITE_TAC[SOURCE_REC_FIRE_COMPARANDS;SOURCE_AUX_RULE_FIRE;FST;LENGTH_MAP]);;
let source_nested_runtime_arity_theorems=["SOURCE_NESTED_FIRE_LEVEL_ARITY",SOURCE_NESTED_FIRE_LEVEL_ARITY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED RUNTIME ARITY VERIFIED] %s\n%!" name)source_nested_runtime_arity_theorems;;
