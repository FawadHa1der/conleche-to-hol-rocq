(* Each selected normalized field is the output of its actual sequential
   callback at the exact binder depth. Its arity uses that execution. *)
open Con_leche;;
open Source_nested_telescope_walk;;
open Source_occurring_leaf_arity;;
open Source_hole_image_lookup;;
let SOURCE_NEST_FIELDS_SELECTED_CALL = prove
 (`!n rec prog base j cur st ks nds body st' l nd.
   source_nestFields rec prog base n j cur st=INR(ks,(nds,(body,st'))) /\
   source_nthOption nds l=SOME nd ==>
   ?raw before q. rec prog(base+j+l)0 raw before=INR q /\ FST(SND q)=nd`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_NEST_FIELDS;injectivity "sum";PAIR_EQ] THEN
    STRIP_TAC THEN SUBGOAL_THEN `nds=([]:kexpr list)` SUBST_ALL_TAC THENL [ASM_MESON_TAC[];ALL_TAC] THEN
    UNDISCH_TAC `source_nthOption([]:kexpr list)l=SOME nd` THEN
    REWRITE_TAC[SOURCE_NTH_OPTION;LENGTH;LT;distinctness "option"];
    POP_ASSUM(LABEL_TAC "IH")] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`n:num`;
    `rec:source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state))`;
    `prog:source_nest_hole list`;`base:num`;`j:num`;`cur:kexpr`;`st:source_nest_state`;
    `ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;`st':source_nest_state`]SOURCE_NEST_FIELDS_STEP_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `A:kexpr`(X_CHOOSE_THEN `B:kexpr`
    (X_CHOOSE_THEN `q:source_nest_kind#(kexpr#source_nest_state)`(X_CHOOSE_THEN `ks':source_nest_kind list`
     (X_CHOOSE_THEN `nds':kexpr list` STRIP_ASSUME_TAC))))) THEN
  MP_TAC(SPEC `l:num` num_CASES) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC(X_CHOOSE_THEN `m:num` SUBST_ALL_TAC)) THENL
   [UNDISCH_TAC `source_nthOption(nds:kexpr list)0=SOME nd` THEN
    ASM_REWRITE_TAC[SOURCE_NTH_OPTION_CONS;injectivity "option"] THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC[`A:kexpr`;`st:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`] THEN
    ASM_REWRITE_TAC[ADD_CLAUSES];
    SUBGOAL_THEN `source_nthOption(nds':kexpr list)m=SOME nd` ASSUME_TAC THENL
     [UNDISCH_TAC `source_nthOption(nds:kexpr list)(SUC m)=SOME nd` THEN
      ASM_REWRITE_TAC[SOURCE_NTH_OPTION_CONS];ALL_TAC] THEN
    REMOVE_THEN "IH"(MP_TAC o SPECL[
      `rec:source_nest_hole list->num->num->kexpr->source_nest_state->source_error+(source_nest_kind#(kexpr#source_nest_state))`;
      `prog:source_nest_hole list`;`base:num`;`SUC j`;`source_inst1(EFVar(base+j)A)0 B`;
      `SND(SND(q:source_nest_kind#(kexpr#source_nest_state)))`;`ks':source_nest_kind list`;`nds':kexpr list`;
      `body:kexpr`;`st':source_nest_state`;`m:num`;`nd:kexpr`]) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES]]);;
let SOURCE_CHECKED_FIELD_LEAF_ARITY = prove
 (`!nf r env ctx fuel prog base j crest st ks nds body st' l nd n us cv caps ps fs s cs.
   source_ctxFind ctx=Env_find env /\ Env_find env n=SOME(CIIndAll cv caps) /\
   cv_type cv=source_mkPis ps(source_mkPis fs(ESort s)) /\
   source_nestContainer ctx n=SOME(LENGTH ps,cs) /\
   source_hiAt ctx(LENGTH prog)<=base /\
   source_nestFields(source_nestPos r env ctx fuel)prog base nf j crest st=INR(ks,(nds,(body,st'))) /\
   source_nthOption nds l=SOME nd /\
   source_nestOcc(source_ctxNames ctx)0 0(source_replaceFVars(source_nestHoleImg ctx prog)nd) /\
   getAppFn(source_piResult(source_replaceFVars(source_nestHoleImg ctx prog)nd))=EConst n us ==>
   LENGTH(getAppArgs(source_piResult(source_replaceFVars(source_nestHoleImg ctx prog)nd)))=
    LENGTH ps+LENGTH fs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`nf:num`;`source_nestPos r env ctx fuel`;`prog:source_nest_hole list`;`base:num`;`j:num`;
    `crest:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;`nds:kexpr list`;`body:kexpr`;
    `st':source_nest_state`;`l:num`;`nd:kexpr`]SOURCE_NEST_FIELDS_SELECTED_CALL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `raw:kexpr`(X_CHOOSE_THEN `before:source_nest_state`
    (X_CHOOSE_THEN `q:source_nest_kind#(kexpr#source_nest_state)` STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL[`fuel:num`;`r:source_calls`;`env:kenv`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;
    `base+j+l`;`0`;`raw:kexpr`;`before:source_nest_state`;`q:source_nest_kind#(kexpr#source_nest_state)`;
    `n:kname`;`us:klevel list`;`cv:constant_val`;`caps:ind_caps`;`ps:kexpr list`;`fs:kexpr list`;
    `s:klevel`;`cs:(constant_val#num)list`]SOURCE_NEST_POS_OCCURRING_LEAF_ARITY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `base:num` THEN ASM_REWRITE_TAC[LE_ADD]);;
let source_checked_field_leaf_arity_theorems=[
 "SOURCE_NEST_FIELDS_SELECTED_CALL",SOURCE_NEST_FIELDS_SELECTED_CALL;
 "SOURCE_CHECKED_FIELD_LEAF_ARITY",SOURCE_CHECKED_FIELD_LEAF_ARITY];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CHECKED FIELD LEAF ARITY VERIFIED] %s\n%!" name)source_checked_field_leaf_arity_theorems;;
