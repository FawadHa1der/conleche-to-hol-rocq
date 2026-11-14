(* Exact bounded field-table selection retains the corresponding actual
   kind vector; no replacement field list or inferred positivity tags. *)
open Con_leche;;
open Source_ctor_row_support;;
open Source_recursive_reading_rows;;
open Source_accepted_recursive_readings;;
let SOURCE_CTOR_FIELDS_INVERSE = prove
 (`!cs outs d j fs. source_nthOption(source_ctorFields d cs outs)j=SOME fs ==>
   ?c q. source_nthOption cs j=SOME c /\ source_nthOption outs j=SOME q /\
     fs=source_readCtorFields d(SND c)(SND q)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CTOR_FIELDS;SOURCE_CTOR_READINGS;SOURCE_ZIP;MAP;SOURCE_NTH_OPTION;LENGTH;LT;distinctness "option"];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `outs:(source_nest_kind list#kexpr)list`(cases "list")) THENL
   [REWRITE_TAC[SOURCE_CTOR_FIELDS;SOURCE_CTOR_READINGS;SOURCE_ZIP;MAP;SOURCE_NTH_OPTION;LENGTH;LT;distinctness "option"];ALL_TAC] THEN
  STRUCT_CASES_TAC(SPEC `j:num` num_CASES) THEN
  REWRITE_TAC[SOURCE_CTOR_FIELDS;SOURCE_CTOR_READINGS;SOURCE_ZIP;MAP;FST;SND;SOURCE_NTH_OPTION_CONS;injectivity "option"] THENL
   [MESON_TAC[];
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL[`a1:(source_nest_kind list#kexpr)list`;`d:num`;`n:num`;`fs:kexpr list`]) THEN
    ASM_REWRITE_TAC[SOURCE_CTOR_FIELDS;SOURCE_CTOR_READINGS] THEN MESON_TAC[]]);;
let SOURCE_CTOR_ORDINARY_AT = prove
 (`!cs outs S cval env phi d k j fs.
   ALL2(source_ctorOrdinaryReading S cval env phi d k)cs outs /\ source_nthOption(source_ctorFields d cs outs)j=SOME fs ==>
   source_ordinaryReadings S cval env phi k
     (\i. source_kindOrdinary(source_getDefault(FST(source_getDefault outs j([],EBVar 0)))i SourceOrdinary))0 fs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`cs:(constant_val#num)list`;`outs:(source_nest_kind list#kexpr)list`;`d:num`;`j:num`;`fs:kexpr list`]
    SOURCE_CTOR_FIELDS_INVERSE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:constant_val#num`(X_CHOOSE_THEN `q:source_nest_kind list#kexpr` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `source_ctorOrdinaryReading S cval env phi d k c q` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_ALL2_NTH THEN MAP_EVERY EXISTS_TAC[`cs:(constant_val#num)list`;`outs:(source_nest_kind list#kexpr)list`;`j:num`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_getDefault outs j([],EBVar 0)=q:source_nest_kind list#kexpr` SUBST1_TAC THENL
   [MATCH_MP_TAC SOURCE_GET_DEFAULT_NTH THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[SOURCE_CTOR_ORDINARY_READING]]);;
let SOURCE_RECORDED_ORDINARY_AT = prove
 (`!ctx p outs S cval env phi m j fs. source_ctxNames ctx=source_memberNames p /\ m<LENGTH(source_ctxNames ctx) /\
   ALL2(ALL2(source_ctorOrdinaryReading S cval env phi
     (source_ctxNumParams ctx+LENGTH(source_ctxNames ctx))(LENGTH(source_ctxNames ctx))))
      (MAP source_ms_ctors(source_bs_members p))outs /\ source_nthOption(source_recordedFields ctx p outs m)j=SOME fs ==>
   source_ordinaryReadings S cval env phi(LENGTH(source_ctxNames ctx))
    (\i. source_kindOrdinary(source_getDefault(FST(source_getDefault(source_getDefault outs m[])j([],EBVar 0)))i SourceOrdinary))0 fs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SOURCE_CTOR_ORDINARY_AT THEN
  MAP_EVERY EXISTS_TAC[`source_ms_ctors(source_blockMemberAt p m)`;`source_ctxNumParams ctx+LENGTH(source_ctxNames ctx)`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SOURCE_CTOR_RELATION_AT THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    UNDISCH_TAC `source_nthOption(source_recordedFields ctx p outs m)j=SOME fs` THEN
    REWRITE_TAC[SOURCE_RECORDED_FIELDS;SOURCE_BOUNDED_CTOR_FIELDS;EQT_INTRO(ASSUME `m<LENGTH(source_ctxNames ctx)`)]]);;
let SOURCE_ACCEPTED_RECURSIVE_ORDINARY_AT = prove
 (`!ds r pins base p isRec out cvs p1 ctx hs cr css sorts mode outs st S cval env phi m j fs.
   source_checkFullFold r pins source_fullEmpty ds=INR base /\
   source_checkBlockInds r(source_flattenEnv base)p isRec=INR(out,cvs,p1) /\
   source_blockNestCtx p1 cvs(Env_find out)=INR(ctx,hs) /\
   source_checkBlockCtors cr out out p1(source_zip(source_bs_members p1)cvs)=INR(css,sorts) /\
   source_nestRoot(source_core mode)out ctx hs css source_emptyNestState=INR(outs,st) /\
   m<LENGTH(source_ctxNames ctx) /\ source_nthOption(source_recordedFields ctx p1 outs m)j=SOME fs ==>
   source_ordinaryReadings S cval env phi(LENGTH(source_ctxNames ctx))
    (\i. source_kindOrdinary(source_getDefault(FST(source_getDefault(source_getDefault outs m[])j([],EBVar 0)))i SourceOrdinary))0 fs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`ctx:source_nest_ctx`;`p1:source_block_shape`;`outs:((source_nest_kind list#kexpr)list)list`;
    `S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`m:num`;`j:num`;`fs:kexpr list`] SOURCE_RECORDED_ORDINARY_AT) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[Source_accepted_root_records.SOURCE_BLOCK_CONTEXT_GEOMETRY];
    MATCH_MP_TAC SOURCE_ACCEPTED_RECURSIVE_ORDINARY_READINGS THEN
    MAP_EVERY EXISTS_TAC[`ds:kdeclaration list`;`r:source_calls`;`pins:nat_pin_set list`;`base:source_full_env`;
      `p:source_block_shape`;`isRec:bool`;`out:kenv`;`cvs:constant_val list`;`hs:kexpr list`;`cr:source_calls`;
      `css:((constant_val#num)list)list`;`sorts:((klevel list)list)list`;`mode:source_mode`;`st:source_nest_state`] THEN ASM_REWRITE_TAC[]]);;
let source_recursive_reading_table_theorems = [
 "SOURCE_CTOR_FIELDS_INVERSE",SOURCE_CTOR_FIELDS_INVERSE;
 "SOURCE_CTOR_ORDINARY_AT",SOURCE_CTOR_ORDINARY_AT;
 "SOURCE_RECORDED_ORDINARY_AT",SOURCE_RECORDED_ORDINARY_AT;
 "SOURCE_ACCEPTED_RECURSIVE_ORDINARY_AT",SOURCE_ACCEPTED_RECURSIVE_ORDINARY_AT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] then failwith("Open hypotheses in "^name);
 Printf.printf "[SOURCE RECURSIVE READING TABLE VERIFIED] %s\n%!" name)source_recursive_reading_table_theorems;;
