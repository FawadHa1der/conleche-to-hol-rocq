(* Constructor fields need prior support independently of the new return
   head. Opening a Pi with a supported variable preserves this distinction. *)
open Con_leche;;
open Source_resolution_crest;;
let SOURCE_PI_DOMAINS_RESOLVED = new_definition
 `source_piDomainsResolved support e <=> ALL(source_constsResolve support)(FST(source_piBinders e))`;;
let SOURCE_PI_DOMAINS_RESOLVED_PARTS = prove
 (`!support A B. source_piDomainsResolved support(EForall A B) <=>
   source_constsResolve support A /\ source_piDomainsResolved support B`,
  REWRITE_TAC[SOURCE_PI_DOMAINS_RESOLVED;SOURCE_PI_BINDERS;FST;ALL]);;
let SOURCE_DOMAINS_INSTANTIATE_RESOLVES = prove
 (`!e support i ty k. source_piDomainsResolved support e /\ source_constsResolve support ty ==>
   source_piDomainsResolved support(source_inst1(EFVar i ty)k e)`,
  MATCH_MP_TAC expr_INDUCT THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[SOURCE_PI_DOMAINS_RESOLVED;SOURCE_PI_BINDERS;FST;ALL;SOURCE_INST1] THEN
  REPEAT STRIP_TAC THEN REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_PI_BINDERS;FST;ALL]) THEN
  ASM_MESON_TAC[SOURCE_RESOLVE_INSTANTIATE;SOURCE_CONSTS_RESOLVE]);;
let SOURCE_PHS_DOMAINS_RESOLVES = prove
 (`!args e support tail. (!a. MEM a args ==> ?i ty. a=EFVar i ty /\ source_constsResolve support ty) /\
   source_piDomainsResolved support e /\ source_instPisWith args e=SOME tail ==> source_piDomainsResolved support tail`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[SOURCE_INST_PIS_WITH;injectivity "option"] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `e:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_INST_PIS_WITH;distinctness "option";MEM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?i ty. h=EFVar i ty /\ source_constsResolve support ty`
    (X_CHOOSE_THEN `i:num`(X_CHOOSE_THEN `ty:kexpr` STRIP_ASSUME_TAC)) THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL[`source_inst1 h 0 a1`;`support:kenv`;`tail:kexpr`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[];
    MATCH_MP_TAC SOURCE_DOMAINS_INSTANTIATE_RESOLVES THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[SOURCE_PI_DOMAINS_RESOLVED_PARTS]]);;
let SOURCE_FIELDS_DOMAINS_RESOLVES = prove
 (`!n support ctx r env fuel prog base j cur st ks nds body st'. source_resolutionCalls support env r /\
   source_piDomainsResolved support cur /\
   source_nestFields(source_nestPos r env ctx fuel)prog base n j cur st=INR(ks,(nds,(body,st'))) ==>
   ALL(source_constsResolve support)nds`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_FIELDS;injectivity "sum";PAIR_EQ] THEN MESON_TAC[ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `cur:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_NEST_FIELDS;SOURCE_FAIL;distinctness "sum";SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `q:source_nest_kind#(kexpr#source_nest_state)`(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))` STRIP_ASSUME_TAC))))) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[SOURCE_PI_DOMAINS_RESOLVED_PARTS](ASSUME `source_piDomainsResolved support(EForall a0 a1)`)) THEN
  SUBGOAL_THEN `source_piDomainsResolved support(source_inst1(EFVar(base+j)a0)0 a1)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_DOMAINS_INSTANTIATE_RESOLVES THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_constsResolve support(FST(SND(q:source_nest_kind#(kexpr#source_nest_state))))` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_POS_RESOLVES];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_constsResolve support)(FST(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL[`support:kenv`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:num`;
      `prog:source_nest_hole list`;`base:num`;`SUC j`;`source_inst1(EFVar(base+j)a0)0 a1`;
      `SND(SND(q:source_nest_kind#(kexpr#source_nest_state)))`;
      `FST(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))`;
      `FST(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))`;
      `FST(SND(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`;
      `SND(SND(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`]) THEN
    ASM_REWRITE_TAC[PAIR] THEN ASM_MESON_TAC[PAIR];ALL_TAC] THEN
  ASM_MESON_TAC[ALL;FST;SND]);;
let source_resolution_domains_theorems=[
 "SOURCE_PI_DOMAINS_RESOLVED_PARTS",SOURCE_PI_DOMAINS_RESOLVED_PARTS;
 "SOURCE_DOMAINS_INSTANTIATE_RESOLVES",SOURCE_DOMAINS_INSTANTIATE_RESOLVES;
 "SOURCE_PHS_DOMAINS_RESOLVES",SOURCE_PHS_DOMAINS_RESOLVES;
 "SOURCE_FIELDS_DOMAINS_RESOLVES",SOURCE_FIELDS_DOMAINS_RESOLVES];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RESOLUTION DOMAINS VERIFIED] %s\n%!" name)source_resolution_domains_theorems;;
