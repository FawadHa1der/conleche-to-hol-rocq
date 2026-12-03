(* Actual left-to-right equality and level-list checks. Early failures
   preserve the state reached by the comparisons already executed. *)
open Con_leche;;
open Level_compare;;
open Source_inference;;
open Source_quick;;
open Source_syntax;;
open Source_frame;;
open Source_nat_reduction;;
open Source_cached_calls;;
open Source_cached_effect_simulation;;
open Source_cached_level_operation;;
open Source_fuel_run_composition;;
open Source_success_refinement;;
open Source_knot_fuel_monotone;;
open Source_refinement_primitives;;
open Source_refinement_inference;;
let SOURCE_CACHED_DEFEQ_LIST = new_recursive_definition list_RECURSION
 `(!r d ys.source_cachedDefeqList [] r d ys=source_cachedPure(ys=[])) /\
  (!a rest r d ys.source_cachedDefeqList(CONS a rest)r d ys=match ys with
    []->source_cachedPure F | CONS b tail->source_cachedBind(source_cachedCallDefeq r d a b)
     (\ok.if ok then source_cachedDefeqList rest r d tail else source_cachedPure F))`;;
let SOURCE_CACHED_EQUIV_LIST = new_recursive_definition list_RECURSION
 `(!ys.source_cachedEquivList [] ys=source_cachedPure(SOME(ys=[]))) /\
  (!a rest ys.source_cachedEquivList(CONS a rest)ys=match ys with
    []->source_cachedPure(SOME F) | CONS b tail->source_cachedBind(source_cachedEquivM a b)
     (\answer.match answer with NONE->source_cachedPure NONE | SOME ok->
      if ok then source_cachedEquivList rest tail else source_cachedPure(SOME F)))`;;
let SOURCE_CACHED_LIFT_FUELED = new_recursive_definition option_RECURSION
 `(source_cachedLiftFueled site NONE=source_cachedThrow(MK_source_error SourceExhausted site)) /\
  (!b.source_cachedLiftFueled site(SOME b)=source_cachedPure b)`;;
let SOURCE_CACHED_CERT_AT = new_definition
 `source_cachedCertAt mode c=if source_verifiedChecks mode then c else source_cachedPure T`;;
let SOURCE_CACHED_DEFEQ_SPINE = new_definition
 `source_cachedDefeqSpine r d a b=match getAppFn a,getAppFn b with
   EConst n us,EConst m vs->
    if n=m /\ LENGTH(getAppArgs a)=LENGTH(getAppArgs b) then
     source_cachedBind(source_cachedEquivList us vs)(\answer.
      if answer=SOME T then source_cachedDefeqList(REVERSE(getAppArgs a))r d(REVERSE(getAppArgs b))
      else source_cachedPure F)
    else source_cachedPure F
   | _->source_cachedPure F`;;
let SOURCE_CACHED_DEFEQ_RUN_LOCAL = prove
 (`!mode env r d a b st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d a /\ source_frame d b /\ source_cachedCallDefeq r d a b st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_call_defeq(source_pureKnot mode fuel)env d a b)value`,
  MESON_TAC[SOURCE_CACHED_CALLS_SIM;SOURCE_CACHED_RESULT_SIM]);;
let SOURCE_KNOT_DEFEQ_LIST_MONOTONE = prove
 (`!mode env d xs ys.source_fuelMonotone
   (\fuel.source_defEqList(source_pureKnot mode fuel)env d xs ys)`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
  MESON_TAC[SOURCE_DEFEQ_LIST_REFINES;SOURCE_KNOT_FUEL_REFINES;SOURCE_RESULT_REFINES]);;
let SOURCE_CACHED_DEFEQ_LIST_SIMULATION = prove
 (`!xs mode env r d ys st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   ALL(source_frame d)xs /\ ALL(source_frame d)ys /\
   source_cachedDefeqList xs r d ys st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_defEqList(source_pureKnot mode fuel)env d xs ys)value`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_DEFEQ_LIST;SOURCE_CACHED_PURE_RUN;SOURCE_DEFEQ_LIST] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `ys:kexpr list=[]` THENL
   [RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_DEFEQ_LIST;SOURCE_CACHED_PURE_RUN]) THEN
    ASM_REWRITE_TAC[SOURCE_DEFEQ_LIST;SOURCE_FUEL_RUNS_PURE] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `?other others.ys=CONS(other:kexpr)others`
    (X_CHOOSE_THEN `other:kexpr`(X_CHOOSE_THEN `others:kexpr list` SUBST_ALL_TAC)) THENL
   [ASM_MESON_TAC[list_CASES];ALL_TAC] THEN
  SUBGOAL_THEN `?ok interim.source_cachedCallDefeq r d h other st=INR(ok,interim) /\
    (if ok then source_cachedDefeqList t r d others interim else source_cachedPure F interim)=INR(value,next)`
    (X_CHOOSE_THEN `ok:bool`(X_CHOOSE_THEN `interim:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_DEFEQ_LIST;SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env interim /\
    source_fuelRuns(\fuel.source_call_defeq(source_pureKnot mode fuel)env d h other)ok`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_DEFEQ_RUN_LOCAL;ALL];ALL_TAC] THEN
  ASM_CASES_TAC `ok:bool` THENL
   [SUBGOAL_THEN `source_cachedOK mode env next /\
     source_fuelRuns(\fuel.source_defEqList(source_pureKnot mode fuel)env d t others)value`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ALL];ALL_TAC] THEN
    MP_TAC(ISPECL [`\fuel.source_call_defeq(source_pureKnot mode fuel)env d h other`;
      `\fuel.source_defEqList(source_pureKnot mode fuel)env d t others`;`T`;`value:bool`]SOURCE_FUEL_RUNS_COMMON) THEN
    ASM_REWRITE_TAC[SOURCE_KNOT_BINARY_FAMILY_MONOTONE;SOURCE_KNOT_DEFEQ_LIST_MONOTONE] THEN
    DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN ASM_REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `fuel:num` THEN
    ASM_REWRITE_TAC[SOURCE_DEFEQ_LIST;SOURCE_BIND_INR];
    RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN
    UNDISCH_TAC `source_fuelRuns(\fuel.source_call_defeq(source_pureKnot mode fuel)env d h other)ok` THEN
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN
    ASM_REWRITE_TAC[SOURCE_FUEL_RUNS] THEN EXISTS_TAC `fuel:num` THEN
    ASM_REWRITE_TAC[SOURCE_DEFEQ_LIST;SOURCE_BIND_INR] THEN ASM_MESON_TAC[]]);;
let SOURCE_CACHED_EQUIV_LIST_CORRECT = prove
 (`!xs mode env ys st answer next.source_cachedOK mode env st /\
   source_cachedEquivList xs ys st=INR(answer,next) ==>
   answer=uc_equivList xs ys /\ source_cachedOK mode env next`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_EQUIV_LIST;SOURCE_CACHED_PURE_RUN;UC_EQUIVLIST] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `ys:klevel list=[]` THENL
   [RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_EQUIV_LIST;SOURCE_CACHED_PURE_RUN]) THEN
    ASM_REWRITE_TAC[UC_EQUIVLIST;UC_EQUIVLIST_HEAD] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `?other others.ys=CONS(other:klevel)others`
    (X_CHOOSE_THEN `other:klevel`(X_CHOOSE_THEN `others:klevel list` SUBST_ALL_TAC)) THENL
   [ASM_MESON_TAC[list_CASES];ALL_TAC] THEN
  SUBGOAL_THEN `?head interim.source_cachedEquivM h other st=INR(head,interim) /\
    (match head with NONE->source_cachedPure NONE interim | SOME ok->
     if ok then source_cachedEquivList t others interim else source_cachedPure(SOME F)interim)=INR(answer,next)`
    (X_CHOOSE_THEN `head:bool option`(X_CHOOSE_THEN `interim:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_EQUIV_LIST;SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `head=uc_equiv h other /\ source_cachedOK mode env interim` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_CACHED_EQUIV_M_CORRECT];ALL_TAC] THEN
  ASM_CASES_TAC `head:bool option=NONE` THENL
   [RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN
    ASM_REWRITE_TAC[UC_EQUIVLIST;UC_EQUIVLIST_HEAD;UC_AND] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `?flag.head=SOME flag` (X_CHOOSE_TAC `flag:bool`) THENL
   [ASM_MESON_TAC[option_CASES];ALL_TAC] THEN
  BOOL_CASES_TAC `flag:bool` THEN
  RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN
  ASM_REWRITE_TAC[UC_EQUIVLIST;UC_EQUIVLIST_HEAD;UC_AND] THEN ASM_MESON_TAC[]);;
let SOURCE_CACHED_LIFT_FUELED_RUN = prove
 (`!mode env site opt st value next.source_cachedOK mode env st /\
   source_cachedLiftFueled site opt st=INR(value,next) ==>
   next=st /\ source_cachedOK mode env next /\ source_liftFueled site opt=INR value`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `opt:bool option`(cases "option")) THEN
  REWRITE_TAC[SOURCE_CACHED_LIFT_FUELED;SOURCE_CACHED_THROW;SOURCE_CACHED_PURE_RUN;
    SOURCE_LIFT_FUELED;distinctness "sum"] THEN MESON_TAC[]);;
let SOURCE_CACHED_DEFEQ_SPINE_SIMULATION = prove
 (`!mode env r d a b st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d a /\ source_frame d b /\ source_cachedDefeqSpine r d a b st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_defeqSpine(source_pureKnot mode fuel)env d a b)value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL(source_frame d)(REVERSE(getAppArgs a)) /\ ALL(source_frame d)(REVERSE(getAppArgs b))`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_FRAME_MKAPPN;MKAPPN_GETAPP;ALL_MEM;MEM_REVERSE];ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_DEFEQ_SPINE]) THEN REWRITE_TAC[SOURCE_DEFEQ_SPINE] THEN
  REPEAT(FIRST[source_refinement_match_case_tac;source_refinement_cond_tac] THEN
    ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN])) THEN
  ASM_MESON_TAC[SOURCE_CACHED_EQUIV_LIST_CORRECT;SOURCE_CACHED_DEFEQ_LIST_SIMULATION;
    SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN;SOURCE_FUEL_RUNS_PURE]);;
let source_cached_comparison_lists_theorems=[
 "SOURCE_CACHED_DEFEQ_RUN_LOCAL",SOURCE_CACHED_DEFEQ_RUN_LOCAL;
 "SOURCE_KNOT_DEFEQ_LIST_MONOTONE",SOURCE_KNOT_DEFEQ_LIST_MONOTONE;
 "SOURCE_CACHED_DEFEQ_LIST_SIMULATION",SOURCE_CACHED_DEFEQ_LIST_SIMULATION;
 "SOURCE_CACHED_EQUIV_LIST_CORRECT",SOURCE_CACHED_EQUIV_LIST_CORRECT;
 "SOURCE_CACHED_LIFT_FUELED_RUN",SOURCE_CACHED_LIFT_FUELED_RUN;
 "SOURCE_CACHED_DEFEQ_SPINE_SIMULATION",SOURCE_CACHED_DEFEQ_SPINE_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED COMPARISON LISTS VERIFIED] %s\n%!" name)source_cached_comparison_lists_theorems;;
