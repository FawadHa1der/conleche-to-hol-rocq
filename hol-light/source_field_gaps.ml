(* Actual field normalization preserves missing holes from each original
   dependent domain, including later domains opened by previous fields. *)
open Con_leche;;
open Source_domain_gaps;;
open Source_positivity_gaps;;
let SOURCE_NEST_FIELDS_GAPS = prove
 (`!n ctx r env fuel prog base j cur st ks nds body st' p.
   source_callsShift env r /\ source_callsFrames env r /\ source_frame(base+j)cur /\
   p<base+j /\ source_piDomainsGap p cur /\
   source_nestFields(source_nestPos r env ctx fuel)prog base n j cur st=INR(ks,(nds,(body,st'))) ==>
   ALL(source_depthGap p)nds`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_FIELDS;injectivity "sum";PAIR_EQ] THEN MESON_TAC[ALL];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `cur:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_NEST_FIELDS;SOURCE_FAIL;distinctness "sum";SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `q:source_nest_kind#kexpr#source_nest_state`(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `qs:source_nest_kind list#kexpr list#kexpr#source_nest_state` STRIP_ASSUME_TAC)))))))) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[SOURCE_FRAME_PI_PARTS](ASSUME `source_frame(base+j)(EForall a0 a1)`)) THEN
  STRIP_ASSUME_TAC(REWRITE_RULE[SOURCE_PI_DOMAINS_GAP](ASSUME `source_piDomainsGap p(EForall a0 a1)`)) THEN
  SUBGOAL_THEN `source_depthGap p(FST(SND(q:source_nest_kind#kexpr#source_nest_state)))` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_NEST_POS_GAP THEN
    MAP_EVERY EXISTS_TAC[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
     `base+j`;`0`;`a0:kexpr`;`st:source_nest_state`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame(SUC(base+j))(source_inst1(EFVar(base+j)a0)0 a1) /\
   source_piDomainsGap p(source_inst1(EFVar(base+j)a0)0 a1)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC SOURCE_FRAME_OPEN;MATCH_MP_TAC SOURCE_PI_DOMAINS_GAP_OPEN] THEN
    ASM_REWRITE_TAC[SOURCE_PI_DOMAINS_GAP];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_depthGap p)(FST(SND(qs:source_nest_kind list#kexpr list#kexpr#source_nest_state)))` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:num`;
      `prog:source_nest_hole list`;`base:num`;`SUC j`;`source_inst1(EFVar(base+j)a0)0 a1`;
      `SND(SND(q:source_nest_kind#kexpr#source_nest_state))`;
      `FST(qs:source_nest_kind list#kexpr list#kexpr#source_nest_state)`;
      `FST(SND(qs:source_nest_kind list#kexpr list#kexpr#source_nest_state))`;
      `FST(SND(SND(qs:source_nest_kind list#kexpr list#kexpr#source_nest_state)))`;
      `SND(SND(SND(qs:source_nest_kind list#kexpr list#kexpr#source_nest_state)))`;`p:num`]) THEN
    ASM_REWRITE_TAC[PAIR;ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[LT_SUC_LE;LT_IMP_LE];
      MP_TAC(ISPEC `qs:source_nest_kind list#kexpr list#kexpr#source_nest_state` PAIR) THEN
      MP_TAC(ISPEC `SND(qs:source_nest_kind list#kexpr list#kexpr#source_nest_state)` PAIR) THEN ASM_MESON_TAC[]];
    ASM_MESON_TAC[ALL]]);;
let source_field_gaps_theorems=["SOURCE_NEST_FIELDS_GAPS",SOURCE_NEST_FIELDS_GAPS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE FIELD GAPS VERIFIED] %s\n%!" name)source_field_gaps_theorems;;
