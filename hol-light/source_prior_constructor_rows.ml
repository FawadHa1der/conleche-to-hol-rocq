(* Finite support is attached to the exact returned constructor row.
   The recursive callback laws are supplied by the proved fuel induction. *)
open Con_leche;;
open Source_constructor_key_rows;;
open Source_root_variable_crest;;
open Source_nested_prior_fuel_telescope;;
let SOURCE_FINITE_FIELD_ROW = new_definition
 `source_finiteFieldRow S cval env phi r ctx fuel prog hi rel (c:constant_val#num)(row:source_nest_kind list#kexpr) <=>
   ?crest before nds body after.
    source_frame hi crest /\
    source_nestFields(source_nestPos r env ctx(fuel crest))prog hi(SND c)0 crest before=
      INR(FST row,(nds,(body,after))) /\
    SND row=source_closeTelescope nds hi body /\ source_nestResHead body /\
    ALL(\a. ~source_nestOcc(source_ctxNames ctx)(source_ctxNumParams ctx)hi a)(getAppArgs body) /\
    (!i. i<SND c /\ ~source_kindOrdinary(source_getDefault(FST row)i SourceOrdinary) ==>
      ~source_structUsedLater(source_closeTelescope nds hi body)0 i) /\
    source_nestedTelescopeSteps S cval env phi ctx(Level_eval phi(source_ctxSort ctx))prog hi nds
      (source_closedOccurrence ctx prog hi)rel`;;
let SOURCE_PRIOR_CTORS_FINITE_ROWS = prove
 (`!S cval env phi r ctx blocks prior fuel prog hi us ds names holes cs st outs st' rel.
   SetTheory S /\ source_callsSound S cval env phi r /\ source_whnfFrames r env /\
   GradedEnvModel S env cval /\ source_envScoped env /\ source_ctxFind ctx=Env_find env /\
   source_lfpStoredRecords S env cval blocks /\ source_lfpFormerCover prior blocks /\
   source_lookupGrowth prior env /\ source_storedResolved prior env /\ source_resolutionCalls prior env r /\
   source_lfpShapeCoverage blocks /\ source_lfpCtorSyntaxCoverage env blocks /\
   source_lfpCtorReturnGuardCoverage env blocks /\ source_lfpCtorResultCoverage env blocks /\
   source_lfpFieldBoundCoverage S blocks /\
   LENGTH names=LENGTH holes /\ hi=LENGTH(APPEND ds holes) /\ source_boundVariables(APPEND ds holes) /\
   (!c. MEM c cs ==> source_fvarRange(cv_type(FST c))=0 /\ source_bvarBound(cv_type(FST c))=0) /\
   (!c crest. MEM c cs /\
    source_nestCrest names us ds holes(source_instantiateLevels(cv_lparams(FST c))us(cv_type(FST c)))=SOME crest ==>
    source_constsResolve prior crest) /\
   (!rho rho'. rel rho rho' ==>
    GSat S cval env(source_variableContext(APPEND ds holes))phi rho /\
    GSat S cval env(source_variableContext(APPEND ds holes))phi rho') /\
   source_nestedRelationFrame S ctx(Level_eval phi(source_ctxSort ctx))prog hi rel /\
   source_keysAll(source_nestedKeyUsable S cval env phi ctx)st /\
   source_nestCtors ctx r env(\crest. source_nestPos r env ctx(fuel crest))prog hi us ds names holes cs st=INR(outs,st') ==>
   source_keysAll(source_nestedKeyUsable S cval env phi ctx)st' /\
   ALL2(source_finiteFieldRow S cval env phi r ctx fuel prog hi rel)cs outs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL[`cs:(constant_val#num)list`;`source_nestedKeyUsable S cval env phi ctx`;
   `source_finiteFieldRow S cval env phi r ctx fuel prog hi rel`;`ctx:source_nest_ctx`;`r:source_calls`;`env:kenv`;
   `\crest. source_nestPos r env ctx((fuel:kexpr->num)crest)`;`prog:source_nest_hole list`;`hi:num`;`us:klevel list`;
   `ds:kexpr list`;`names:kname list`;`holes:kexpr list`;`st:source_nest_state`;
   `(outs:(source_nest_kind list#kexpr)list,st':source_nest_state)`]SOURCE_NEST_CTORS_KEY_ROWS) THEN
  REWRITE_TAC[FST;SND] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC[`cv:constant_val`;`nf:num`;`crest:kexpr`;`ty:kexpr`;`u:klevel`;
    `before:source_nest_state`;`q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_constsResolve prior crest` ASSUME_TAC THENL
   [ASM_MESON_TAC[FST];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestedVariableTypes S cval env phi rel hi crest` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CHECKED_RELATED_CREST THEN MAP_EVERY EXISTS_TAC
     [`r:source_calls`;`names:kname list`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;
      `source_instantiateLevels(cv_lparams cv)us(cv_type cv)`;`ty:kexpr`;`u:klevel`] THEN
    ASM_REWRITE_TAC[SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND] THEN ASM_MESON_TAC[FST];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `hi=LENGTH(APPEND(ds:kexpr list)holes)`]) THEN
  ASSUME_TAC(ASSUME `hi=LENGTH(APPEND(ds:kexpr list)holes)`) THEN
  MP_TAC(SPECL[`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`r:source_calls`;
   `ctx:source_nest_ctx`;`blocks:source_lfp_datum list`;`(fuel:kexpr->num)crest`;`prog:source_nest_hole list`;
   `hi:num`;`nf:num`;`0`;`crest:kexpr`;`before:source_nest_state`;
   `FST(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))`;
   `FST(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))`;
   `FST(SND(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`;
   `SND(SND(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`;
   `rel:(num->V)->(num->V)->bool`;`prior:kenv`]SOURCE_NEST_FIELDS_PRIOR_FINITE_SUPPORT) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES;PAIR] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SOURCE_FINITE_FIELD_ROW;FST;SND] THEN
  MAP_EVERY EXISTS_TAC[`crest:kexpr`;`before:source_nest_state`;
   `FST(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state))))`;
   `FST(SND(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`;
   `SND(SND(SND(q:source_nest_kind list#(kexpr list#(kexpr#source_nest_state)))))`] THEN
  ASM_REWRITE_TAC[PAIR] THEN
  MP_TAC(SPECL[`names:kname list`;`us:klevel list`;`ds:kexpr list`;`holes:kexpr list`;
    `source_instantiateLevels(cv_lparams cv)us(cv_type cv)`;`crest:kexpr`]SOURCE_CREST_FRAME) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[SOURCE_LEVELS_RANGE;SOURCE_LEVELS_BOUND] THEN
  ASM_MESON_TAC[FST;LE_0]);;
let source_prior_constructor_rows_theorems=["SOURCE_PRIOR_CTORS_FINITE_ROWS",SOURCE_PRIOR_CTORS_FINITE_ROWS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE PRIOR CONSTRUCTOR ROWS VERIFIED] %s\n%!" name)source_prior_constructor_rows_theorems;;
