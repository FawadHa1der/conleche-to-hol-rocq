(* The actual checked telescope has one universally small support bound
   depending only on the finite root parameter slots. This is the bound
   used by fresh and cached nested-container frames. *)
open Con_leche;;
open Source_nested_telescope_extract;;
open Source_nested_telescope_steps;;
open Source_nested_bound_invariant;;
open Source_nested_finite_bounds;;
open Source_nested_finite_readings;;
open Source_masked_telescope_bounds;;
open Source_recursive_telescope_access;;
open Source_recursive_ordinary_readings;;
open Source_field_frames;;
let SOURCE_CHECKED_NESTED_FINITE_SUPPORT = prove
 (`!n ctx r checkEnv fuel prog np k cur st ks nds body st' S cval env phi w q rel.
   SetTheory S /\ source_whnfFrames r checkEnv /\ source_frame(np+k)cur /\
   source_ctxNumParams ctx=np /\ source_hiAt ctx(LENGTH prog)=np+k /\
   source_nestFields(source_nestPos r checkEnv ctx fuel)prog(np+k)n 0 cur st=INR(ks,(nds,(body,st'))) /\
   (!j. j<n /\ ~source_kindOrdinary(source_getDefault ks j SourceOrdinary) ==>
     ~source_structUsedLater(source_closeTelescope nds(np+k)body)0 j) /\
   source_nestedTelescopeSteps S cval env phi ctx w prog(np+k)nds q rel /\
   source_fieldsBoundOn S cval env phi w rel(source_readFields(np+k)nds) ==>
   ?bound. (!rho. source_smallAt S w(bound rho)) /\
    (!rho rho'. (!i. k<=i /\ i<np+k ==> rho i=rho' i) ==> bound rho=bound rho') /\
    (!rho xs. rel rho rho /\ source_spineFit S cval env phi rho(source_readFields(np+k)nds)xs ==>
     ?b g:V->num#V list#V. c_subset(st_core S)b(bound rho) /\
      (!z. st_mem S z b ==> source_occAdm q(g z) /\ source_occHolds S rho(g z)) /\
      (!rho'. rel rho rho' /\ (!z. st_mem S z b ==> source_occHolds S rho'(g z)) ==>
       source_spineFit S cval env phi rho'(source_readFields(np+k)nds)xs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(nds:kexpr list)=n` ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_NEST_FIELDS_LENGTH];ALL_TAC] THEN
  SUBGOAL_THEN `source_rawFieldFrames(np+k)nds /\ source_frame(np+k+LENGTH(nds:kexpr list))body` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL[`n:num`;`ctx:source_nest_ctx`;`r:source_calls`;`checkEnv:kenv`;`fuel:num`;
    `prog:source_nest_hole list`;`np+k`;`0`;`cur:kexpr`;`st:source_nest_state`;`ks:source_nest_kind list`;
    `nds:kexpr list`;`body:kexpr`;`st':source_nest_state`]SOURCE_NEST_FIELDS_FRAMES) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES;ADD_ASSOC];ALL_TAC] THEN
  MP_TAC(SPECL[`nds:kexpr list`;`S:st_ops`;`cval:kname->(kname->num)->V`;`env:kenv`;`phi:kname->num`;
   `ctx:source_nest_ctx`;`w:num`;`prog:source_nest_hole list`;`np+k`;`q:num->num->bool`;`rel:(num->V)->(num->V)->bool`]
   SOURCE_NESTED_TELESCOPE_EXTRACT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `af:num->(num->V)->V`(CONJUNCTS_THEN2(LABEL_TAC "field_invariants")STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!l rho rho'. source_telescopeAgree k(\j. source_kindOrdinary(source_getDefault ks j SourceOrdinary))l rho rho' ==>
    (af:num->(num->V)->V)l rho=af l rho'` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_U4_BOUND_UNIFORM THEN
    MAP_EVERY EXISTS_TAC[`S:st_ops`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`nds:kexpr list`;`body:kexpr`;`np:num`] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "field_invariants"(MP_TAC o REWRITE_RULE[SOURCE_NESTED_FIELD_INVARIANTS;ASSUME `LENGTH(nds:kexpr list)=n`;ADD_ASSOC]) THEN
    REWRITE_TAC[ADD_ASSOC];ALL_TAC] THEN
  SUBGOAL_THEN `!l rho rho'. source_maskedTelescopeAgree(\i. k<=i /\ i<np+k)
    (\j. source_kindOrdinary(source_getDefault ks j SourceOrdinary))l rho rho' ==> (af:num->(num->V)->V)l rho=af l rho'` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_U4_BOUND_FINITE THEN
    MAP_EVERY EXISTS_TAC[`S:st_ops`;`ctx:source_nest_ctx`;`prog:source_nest_hole list`;`nds:kexpr list`;`body:kexpr`] THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "field_invariants"(MP_TAC o REWRITE_RULE[SOURCE_NESTED_FIELD_INVARIANTS;ASSUME `LENGTH(nds:kexpr list)=n`;ADD_ASSOC]) THEN
    REWRITE_TAC[ADD_ASSOC];ALL_TAC] THEN
  SUBGOAL_THEN `source_ordinaryReadings S cval env phi k(\j. source_kindOrdinary(source_getDefault ks j SourceOrdinary))0(source_readFields(np+k)nds)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CHECKED_FIELDS_ORDINARY_READINGS THEN
    MAP_EVERY EXISTS_TAC[`n:num`;`ctx:source_nest_ctx`;`r:source_calls`;`checkEnv:kenv`;`fuel:num`;
     `prog:source_nest_hole list`;`cur:kexpr`;`st:source_nest_state`;`body:kexpr`;`st':source_nest_state`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_maskedOrdinaryReadings S cval env phi(\i. k<=i /\ i<np+k)
    (\j. source_kindOrdinary(source_getDefault ks j SourceOrdinary))0(source_readFields(np+k)nds)` ASSUME_TAC THENL
   [MATCH_MP_TAC SOURCE_CHECKED_FIELDS_MASKED_READINGS THEN
    MAP_EVERY EXISTS_TAC[`n:num`;`ctx:source_nest_ctx`;`r:source_calls`;`checkEnv:kenv`;`fuel:num`;
     `prog:source_nest_hole list`;`cur:kexpr`;`st:source_nest_state`;`body:kexpr`;`st':source_nest_state`] THEN ASM_REWRITE_TAC[];ALL_TAC] THEN
  EXISTS_TAC `source_telescopeBound S cval env phi w(\j. source_kindOrdinary(source_getDefault ks j SourceOrdinary))af(source_readFields(np+k)nds)0` THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[SOURCE_TELESCOPE_BOUND_SMALL];
    MAP_EVERY X_GEN_TAC[`rho:num->V`;`rho':num->V`] THEN DISCH_TAC THEN
    MATCH_MP_TAC SOURCE_MASKED_TELESCOPE_BOUND_AGREE THEN EXISTS_TAC `\i. k<=i /\ i<np+k` THEN
    ASM_REWRITE_TAC[SOURCE_MASKED_TELESCOPE_AGREE;LT;LE_0;SUB_0];
    MAP_EVERY X_GEN_TAC[`rho:num->V`;`xs:V list`] THEN STRIP_TAC THEN
    MATCH_MP_TAC SOURCE_TELESCOPE_SUPPORT THEN EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[]]);;
let source_nested_finite_support_theorems=[
 "SOURCE_CHECKED_NESTED_FINITE_SUPPORT",SOURCE_CHECKED_NESTED_FINITE_SUPPORT];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE NESTED FINITE SUPPORT VERIFIED] %s\n%!" name)source_nested_finite_support_theorems;;
