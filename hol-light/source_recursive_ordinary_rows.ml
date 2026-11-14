(* Every ordinary tag in a mixed recursive telescope retains its individual
   no-occurrence guard. The other fields keep their actual recursive tags. *)
open Con_leche;;
open Source_syntax;;
open Source_ordinary_fields;;
open Source_field_frames;;
open Source_ctor_row_support;;
let SOURCE_NEST_FIELDS_ORDINARY_ROWS = prove
 (`!n ctx r env fuel prog base j cur st ks nds body st'.
   source_nestFields(source_nestPos r env ctx fuel)prog base n j cur st=INR(ks,(nds,(body,st'))) ==>
   ALL2(\kind nd. source_kindOrdinary kind ==>
     ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))nd)ks nds`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_FIELDS;injectivity "sum";PAIR_EQ] THEN MESON_TAC[ALL2];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `cur:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_NEST_FIELDS;SOURCE_FAIL;distinctness "sum";SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:source_nest_kind#(kexpr#source_nest_state)`(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `source_kindOrdinary(FST(q:source_nest_kind#(kexpr#source_nest_state))) ==>
     ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)
      (source_hiAt ctx(LENGTH(prog:source_nest_hole list)))(FST(SND q))` ASSUME_TAC THENL
   [DISCH_TAC THEN MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
      `base+j`;`0`;`a0:kexpr`;`st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`]
      SOURCE_NEST_POS_ORDINARY_NO_OCC) THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SOURCE_KIND_ORDINARY_EXACT];ALL_TAC] THEN
  SUBGOAL_THEN `ALL2(\kind nd. source_kindOrdinary kind ==>
     ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))nd)
       (FST(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))(FST(SND qs))` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL[`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:num`;
      `prog:source_nest_hole list`;`base:num`;`SUC j`;`source_inst1(EFVar(base+j)a0)0 a1`;
      `SND(SND(q:source_nest_kind#(kexpr#source_nest_state)))`;
      `FST(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))`;
      `FST(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))`;
      `FST(SND(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`;
      `SND(SND(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`]) THEN ASM_REWRITE_TAC[PAIR] THEN ASM_MESON_TAC[PAIR];
    ASM_MESON_TAC[ALL2]]);;
let SOURCE_NEST_FIELDS_ORDINARY_ENTRY = prove
 (`!n ctx r env fuel prog base j cur st ks nds body st' l nd.
   source_nestFields(source_nestPos r env ctx fuel)prog base n j cur st=INR(ks,(nds,(body,st'))) /\
   source_nthOption nds l=SOME nd /\ source_kindOrdinary(source_getDefault ks l SourceOrdinary) ==>
   ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH prog))nd`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(ks:source_nest_kind list)=n /\ LENGTH(nds:kexpr list)=n` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_FIELDS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `l<LENGTH(ks:source_nest_kind list)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NTH_OPTION_RUN];ALL_TAC] THEN
  MP_TAC(SPECL[`n:num`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;`fuel:num`;
    `prog:source_nest_hole list`;`base:num`;`j:num`;`cur:kexpr`;`st:source_nest_state`;
    `ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`st':source_nest_state`]SOURCE_NEST_FIELDS_ORDINARY_ROWS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL[`ks:source_nest_kind list`;`nds:kexpr list`;
    `\kind nd. source_kindOrdinary kind ==> ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)(source_hiAt ctx(LENGTH(prog:source_nest_hole list)))nd`;
    `l:num`;`EL l(ks:source_nest_kind list)`;`nd:kexpr`]SOURCE_ALL2_NTH) THEN
  ASM_REWRITE_TAC[SOURCE_NTH_OPTION] THEN ASM_MESON_TAC[SOURCE_GET_DEFAULT]);;
let source_recursive_ordinary_rows_theorems = [
 "SOURCE_NEST_FIELDS_ORDINARY_ROWS",SOURCE_NEST_FIELDS_ORDINARY_ROWS;
 "SOURCE_NEST_FIELDS_ORDINARY_ENTRY",SOURCE_NEST_FIELDS_ORDINARY_ENTRY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE ORDINARY ROWS VERIFIED] %s\n%!" name)source_recursive_ordinary_rows_theorems;;
