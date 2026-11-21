(* The real checked row, its prior-supported syntax and accepted payload
   bound supply the finite accessibility witness required by the operator. *)
open Con_leche;;
open Source_prior_constructor_rows;;
open Source_executed_field_reading;;
open Source_resolved_nested_steps;;
open Source_nested_finite_telescope;;
open Source_recursive_reading_support;;
let SOURCE_FINITE_ROW_ACCESS = prove
 (`!S cval env next out phi r ctx fuel c row rel.
   SetTheory S /\ source_whnfFrames r out /\ source_retainedNames cval env next out /\
   source_constsResolve env(SND row) /\
   source_finiteFieldRow S next out phi r ctx fuel [](source_hiAt ctx 0)rel c row /\
   source_fieldsBoundOn S cval env phi(Level_eval phi(source_ctxSort ctx))rel
     (source_readCtorFields(source_hiAt ctx 0)(SND c)(SND row)) ==>
   ?af. (!i rho. source_smallAt S(Level_eval phi(source_ctxSort ctx))(af i rho)) /\
    (!l rho rho'. source_telescopeAgree(LENGTH(source_ctxNames ctx))
      (\j. source_kindOrdinary(source_getDefault(FST(row:source_nest_kind list#kexpr))j SourceOrdinary))l rho rho' ==> af l rho=af l rho') /\
    source_ordinaryReadings S cval env phi(LENGTH(source_ctxNames ctx))
      (\j. source_kindOrdinary(source_getDefault(FST(row:source_nest_kind list#kexpr))j SourceOrdinary))0
      (source_readCtorFields(source_hiAt ctx 0)(SND c)(SND row)) /\
    source_teleAcc S cval env phi(Level_eval phi(source_ctxSort ctx))af 0
      (source_closedOccurrence ctx [](source_hiAt ctx 0))rel
      (source_readCtorFields(source_hiAt ctx 0)(SND c)(SND row)) /\
    source_parameterBound(source_ctxNumParams ctx)(source_hiAt ctx 0)
      (source_telescopeBound S cval env phi(Level_eval phi(source_ctxSort ctx))
       (\j. source_kindOrdinary(source_getDefault(FST(row:source_nest_kind list#kexpr))j SourceOrdinary))af
       (source_readCtorFields(source_hiAt ctx 0)(SND c)(SND row))0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `source_finiteFieldRow S next out phi r ctx fuel [](source_hiAt ctx 0)rel c row` THEN
  REWRITE_TAC[SOURCE_FINITE_FIELD_ROW] THEN
  DISCH_THEN(X_CHOOSE_THEN `crest:kexpr`(X_CHOOSE_THEN `before:source_nest_state`
    (X_CHOOSE_THEN `nds:kexpr list`(X_CHOOSE_THEN `body:kexpr`(X_CHOOSE_THEN `after:source_nest_state` STRIP_ASSUME_TAC))))) THEN
  SUBGOAL_THEN `source_readCtorFields(source_hiAt ctx 0)(SND(c:constant_val#num))(SND(row:source_nest_kind list#kexpr))=
    source_readFields(source_hiAt ctx 0)nds` ASSUME_TAC THENL
   [MP_TAC(SPECL[`SND(c:constant_val#num)`;`ctx:source_nest_ctx`;`r:source_calls`;`out:kenv`;`(fuel:kexpr->num)crest`;
    `[]:source_nest_hole list`;`source_hiAt ctx 0`;`crest:kexpr`;`before:source_nest_state`;
    `FST(row:source_nest_kind list#kexpr)`;`nds:kexpr list`;`body:kexpr`;`after:source_nest_state`]SOURCE_EXECUTED_FIELD_READING) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[];ASM_MESON_TAC[]];ALL_TAC] THEN
  SUBGOAL_THEN `ALL(source_constsResolve env)(source_readFields(source_hiAt ctx 0)nds)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_READ_CTOR_FIELDS_RESOLVES];ALL_TAC] THEN
  SUBGOAL_THEN `source_nestedTelescopeSteps S cval env phi ctx(Level_eval phi(source_ctxSort ctx))[](source_hiAt ctx 0)nds
    (source_closedOccurrence ctx [](source_hiAt ctx 0))rel` ASSUME_TAC THENL
   [MP_TAC(SPECL[`nds:kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`next:kname->(kname->num)->V`;
     `out:kenv`;`phi:kname->num`;`ctx:source_nest_ctx`;`Level_eval phi(source_ctxSort ctx)`;`[]:source_nest_hole list`;
     `source_hiAt ctx 0`;`source_closedOccurrence ctx [](source_hiAt ctx 0)`;`rel:(num->V)->(num->V)->bool`]
     SOURCE_RESOLVED_NESTED_STEPS) THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_ordinaryReadings S cval env phi(LENGTH(source_ctxNames ctx))
    (\j. source_kindOrdinary(source_getDefault(FST(row:source_nest_kind list#kexpr))j SourceOrdinary))0(source_readFields(source_hiAt ctx 0)nds)` ASSUME_TAC THENL
   [REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES] THEN MATCH_MP_TAC SOURCE_CHECKED_FIELDS_ORDINARY_READINGS THEN
    MAP_EVERY EXISTS_TAC[`SND(c:constant_val#num)`;`ctx:source_nest_ctx`;`r:source_calls`;`out:kenv`;`(fuel:kexpr->num)crest`;
     `[]:source_nest_hole list`;`crest:kexpr`;`before:source_nest_state`;`body:kexpr`;`after:source_nest_state`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_HI_AT;ADD_CLAUSES]) THEN ASM_REWRITE_TAC[SOURCE_HI_AT;LENGTH;ADD_CLAUSES];ALL_TAC] THEN
  MP_TAC(SPECL[`SND(c:constant_val#num)`;`ctx:source_nest_ctx`;`r:source_calls`;`out:kenv`;`(fuel:kexpr->num)crest`;
   `[]:source_nest_hole list`;`source_ctxNumParams ctx`;`LENGTH(source_ctxNames ctx)`;`crest:kexpr`;`before:source_nest_state`;
   `FST(row:source_nest_kind list#kexpr)`;`nds:kexpr list`;`body:kexpr`;`after:source_nest_state`;`S:st_ops`;
   `cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;`Level_eval phi(source_ctxSort ctx)`;
   `source_closedOccurrence ctx [](source_hiAt ctx 0)`;`rel:(num->V)->(num->V)->bool`]SOURCE_CHECKED_NESTED_FINITE_TELESCOPE) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_HI_AT;ADD_CLAUSES]) THEN
  REWRITE_TAC[SOURCE_HI_AT;LENGTH;ADD_CLAUSES] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];DISCH_THEN(X_CHOOSE_THEN `af:num->(num->V)->V` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `af:num->(num->V)->V` THEN ASM_REWRITE_TAC[SOURCE_HI_AT;ADD_CLAUSES]);;
let source_finite_row_access_theorems=["SOURCE_FINITE_ROW_ACCESS",SOURCE_FINITE_ROW_ACCESS];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE FINITE ROW ACCESS VERIFIED] %s\n%!" name)source_finite_row_access_theorems;;
