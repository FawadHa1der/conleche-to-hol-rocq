(* Positivity normalizes each domain, but opens the return using the
   original domain annotations. The exact existing opening operation
   therefore recovers its resulting body. *)
open Con_leche;;
open Source_nest_fields;;
open Source_parameter_comparison;;
let SOURCE_NEST_FIELDS_OPENED_TAIL = prove
 (`!n rec prog base j cur st ks nds body st'.
   source_nestFields rec prog base n j cur st=INR(ks,(nds,(body,st'))) ==>
   ?vars. source_openPisAtFvars n cur(base+j)=SOME(vars,body)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_NEST_FIELDS;injectivity "sum";PAIR_EQ;SOURCE_OPEN_PIS_FVARS] THEN
    MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_FIELDS] THEN
  STRUCT_CASES_TAC(ISPEC `cur:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_FAIL;distinctness "sum";SOURCE_BIND_SUCCESS;injectivity "sum";PAIR_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:source_nest_kind#(kexpr#source_nest_state)`
   (CONJUNCTS_THEN2 ASSUME_TAC(X_CHOOSE_THEN `qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))`
      STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `?vars. source_openPisAtFvars n(source_inst1(EFVar(base+j)a0)0 a1)(base+SUC j)=SOME(vars,body)`
    (X_CHOOSE_TAC `vars:kexpr list`) THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC[`rec:source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state))`;
      `prog:source_nest_hole list`;`SND(SND(q:source_nest_kind#(kexpr#source_nest_state)))`;
      `FST(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))`;
      `FST(SND(qs:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))`;`st':source_nest_state`] THEN
    ASM_MESON_TAC[PAIR];ALL_TAC] THEN
  EXISTS_TAC `CONS(EFVar(base+j)a0)vars` THEN REWRITE_TAC[SOURCE_OPEN_PIS_SUC_RUN] THEN
  MAP_EVERY EXISTS_TAC[`a0:kexpr`;`a1:kexpr`;`vars:kexpr list`] THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN ASM_MESON_TAC[ADD_CLAUSES]);;
let SOURCE_NEST_CTOR_OPENED_TAIL = prove
 (`!ctx r env rec prog hi us ds names holes cv nf cs st ks closed outs st'.
   source_nestCtors ctx r env rec prog hi us ds names holes(CONS(cv,nf)cs)st=INR(CONS(ks,closed)outs,st') ==>
   ?crest nds body vars.
    source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams cv)us(cv_type cv))=SOME crest /\
    source_openPisAtFvars nf crest hi=SOME(vars,body) /\
    source_nestResHead body /\ closed=source_closeTelescope nds hi body`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL SOURCE_NEST_CTOR_HEAD_OUTPUT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `crest:kexpr`(X_CHOOSE_THEN `nds:kexpr list`
    (X_CHOOSE_THEN `body:kexpr`(X_CHOOSE_THEN `next:source_nest_state` STRIP_ASSUME_TAC)))) THEN
  MAP_EVERY EXISTS_TAC[`crest:kexpr`;`nds:kexpr list`;`body:kexpr`] THEN
  ASM_MESON_TAC[SOURCE_NEST_FIELDS_OPENED_TAIL;ADD_CLAUSES]);;
let source_ctor_opened_tail_theorems=[
 "SOURCE_NEST_FIELDS_OPENED_TAIL",SOURCE_NEST_FIELDS_OPENED_TAIL;
 "SOURCE_NEST_CTOR_OPENED_TAIL",SOURCE_NEST_CTOR_OPENED_TAIL];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE CTOR OPENED TAIL VERIFIED] %s\n%!" name)source_ctor_opened_tail_theorems;;
