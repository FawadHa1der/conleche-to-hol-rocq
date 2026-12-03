(* Stored rule K bits are the actual constructor/former metadata test,
   preserved under the lookup growth of recursor installation. *)
open Con_leche;;

open Source_rec_store;;
open Source_stored_rule_origins;;
let SOURCE_STORED_RULE_K_ORIGIN = prove
 (`!find cv rp m rhss rl. MEM rl(source_tgtStoredRules find cv rp m rhss) ==>
   (rr_k rl <=> source_recRuleKOf find(rr_ctor rl))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL[`find:kname->constant_info option`;`cv:constant_val`;`rp:num`;`m:source_target_major`;
    `rhss:kexpr list`;`rl:rec_rule`]SOURCE_STORED_RULES_MEMBER) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num`(X_CHOOSE_THEN `ca:constant_val#num`(X_CHOOSE_THEN `rhs:kexpr` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[rr_k;rr_ctor]);;
let SOURCE_REC_RULE_K_GROWTH = prove
 (`!find next ctor. (!n ci. find n=SOME ci ==> next n=SOME ci) /\ source_recRuleKOf find ctor ==>
   source_recRuleKOf next ctor`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[SOURCE_REC_RULE_K_OF] THEN
  DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_TAC `ci:constant_info`)(ISPEC `(find:kname->constant_info option)ctor`(cases "option")) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(next:kname->constant_info option)ctor=SOME ci` ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL[`ctor:kname`;`ci:constant_info`](ASSUME `!n ci. (find:kname->constant_info option)n=SOME ci ==> next n=SOME ci`)) THEN FIRST_ASSUM ACCEPT_TAC;ALL_TAC] THEN
  STRUCT_CASES_THEN ASSUME_TAC(ISPEC `ci:constant_info`(cases "constant_info")) THEN ASM_REWRITE_TAC[] THEN
  (fun ((asl,w)as goal)->let t=find_term(fun t->is_comb t && is_const(rator t) && fst(dest_const(rator t))="getAppFn")w in
    STRUCT_CASES_THEN ASSUME_TAC(ISPEC t(cases "kexpr"))goal) THEN ASM_REWRITE_TAC[] THEN
  (fun ((asl,w)as goal)->let t=find_term(fun t->is_comb t && rator t=`find:kname->constant_info option`)w in
    DISJ_CASES_THEN2 ASSUME_TAC(X_CHOOSE_TAC `info:constant_info`)(ISPEC t(cases "option"))goal) THEN ASM_REWRITE_TAC[] THEN
  (fun ((asl,w)as goal)->let th=List.find(fun th->is_eq(concl th) &&
      rhs(concl th)=`SOME(info:constant_info)` && is_comb(lhs(concl th)) &&
      rator(lhs(concl th))=`find:kname->constant_info option`)(List.map snd asl) in
    ASSUME_TAC(MATCH_MP(SPECL[rand(lhs(concl th));`info:constant_info`]
      (ASSUME `!n ci. (find:kname->constant_info option)n=SOME ci ==> next n=SOME ci`))th)goal) THEN
  STRUCT_CASES_THEN ASSUME_TAC(ISPEC `info:constant_info`(cases "constant_info")) THEN ASM_REWRITE_TAC[]);;
let source_stored_rule_k_origin_theorems=[
 "SOURCE_STORED_RULE_K_ORIGIN",SOURCE_STORED_RULE_K_ORIGIN;
 "SOURCE_REC_RULE_K_GROWTH",SOURCE_REC_RULE_K_GROWTH];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE STORED RULE K ORIGIN VERIFIED] %s\n%!" name)source_stored_rule_k_origin_theorems;;
