(* Literal CoreC quick equality and the guards before lazy delta. The
   level comparison uses its persistent cache; the pi branch opens in
   the right domain and retains both recursive comparison effects. *)
open Con_leche;;
open Level_compare;;
open Source_inference;;
open Source_lambda;;
open Source_quick;;
open Source_defeq_body;;
open Source_frame;;
open Source_io_app;;
open Source_cached_calls;;
open Source_cached_effect_simulation;;
open Source_cached_comparison_lists;;
open Source_cached_proof_irrelevance;;
open Source_cached_lambda_equality;;
open Source_cached_bulk_leaf_simulation;;
open Source_cached_whnf_loop;;
open Source_fuel_run_composition;;
open Source_success_refinement;;
open Source_knot_fuel_monotone;;
open Source_refinement_inference;;
open Source_refinement_primitives;;
open Source_refinement_equality;;
open Source_shift_equality_guards;;
let SOURCE_CACHED_PI_QUICK = new_definition
 `source_cachedPiQuick r d A1 b1 A2 b2=
   source_cachedBind(source_cachedCallDefeq r d A1 A2)(\ok.if ok then
    source_cachedBind(source_cachedOpenPair d A2 b1 b2)(\opened.
     source_cachedBind(source_cachedCallDefeq r(SUC d)(FST opened)(SND opened))
      (\ob.source_cachedPure(SOME ob))) else source_cachedPure(SOME F))`;;
let SOURCE_CACHED_QUICK_DEFEQ = new_definition
 `source_cachedQuickDefeq mode r d a b=if a=b then source_cachedPure(SOME T)
   else match a,b with
    ESort u,ESort v->source_cachedBind(source_cachedCompareLevel u v)
     (\ok.source_cachedPure(SOME ok))
   | ELit l1,ELit l2->source_cachedPure(SOME(l1=l2))
   | EForall A1 b1,EForall A2 b2->source_cachedPiQuick r d A1 b1 A2 b2
   | ELam A1 b1,ELam A2 b2->source_cachedBind
     (source_cachedLams source_lamsFuel mode r d A1 b1 A2 b2)
     (\ok.source_cachedPure(SOME ok))
   | _->source_cachedPure NONE`;;
let SOURCE_CACHED_BOOL_TRUE_SHORTCUT = new_definition
 `source_cachedBoolTrueShortcut r d a=source_cachedBind(source_cachedCallWhnf r d a)
   (\w.source_cachedPure(source_isBoolTrue w))`;;
let SOURCE_CACHED_DEFEQ_OFFSET = new_definition
 `source_cachedDefeqOffset r d a b=if source_isNatZero a /\ source_isNatZero b
   then source_cachedPure(SOME T) else if source_isLit a /\ source_isLit b
   then source_cachedPure NONE else match source_natPred a,source_natPred b with
    SOME x,SOME y->source_cachedBind(source_cachedCallDefeq r d x y)
     (\ok.source_cachedPure(SOME ok)) | _->source_cachedPure NONE`;;
let SOURCE_CACHED_TRY_UNFOLD_PROJ_APP = new_definition
 `source_cachedTryUnfoldProjApp r d e=if source_headIsProj e then
   source_cachedBind(source_cachedCallWhnfCore r F d e)
    (\out.source_cachedPure(if out=e then NONE else SOME out))
   else source_cachedPure NONE`;;
let SOURCE_KNOT_QUICK_MONOTONE = prove
 (`!mode env d a b.source_fuelMonotone
   (\fuel.source_quickDefEq mode(source_pureKnot mode fuel)env d a b)`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
  MESON_TAC[SOURCE_QUICK_REFINES;SOURCE_KNOT_FUEL_REFINES;SOURCE_RESULT_REFINES]);;
let SOURCE_CACHED_PI_QUICK_SIMULATION = prove
 (`!mode env r d A1 b1 A2 b2 st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d(EForall A1 b1) /\ source_frame d(EForall A2 b2) /\
   source_cachedPiQuick r d A1 b1 A2 b2 st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_fuelRuns(\fuel.
    source_bind(source_call_defeq(source_pureKnot mode fuel)env d A1 A2)(\ok.
     if ok then source_bind(source_call_defeq(source_pureKnot mode fuel)env(SUC d)
      (source_inst1(EFVar d A2)0 b1)(source_inst1(EFVar d A2)0 b2))
       (\ob.INR(SOME ob)) else INR(SOME F)))value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `source_frame d A1 /\ source_frame d A2 /\
   source_frame(SUC d)(source_inst1(EFVar d A2)0 b1) /\
   source_frame(SUC d)(source_inst1(EFVar d A2)0 b2)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_FRAME_PI_PARTS;SOURCE_FRAME_OPEN];ALL_TAC] THEN
  SUBGOAL_THEN `?ok first.source_cachedCallDefeq r d A1 A2 st=INR(ok,first) /\
   (if ok then source_cachedBind(source_cachedCallDefeq r(SUC d)
    (source_inst1(EFVar d A2)0 b1)(source_inst1(EFVar d A2)0 b2))
     (\ob.source_cachedPure(SOME ob))first else source_cachedPure(SOME F)first)=INR(value,next)`
   (X_CHOOSE_THEN `ok:bool`(X_CHOOSE_THEN `first:source_cached_state` STRIP_ASSUME_TAC)) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_PI_QUICK;SOURCE_CACHED_BIND_RUN;
     SOURCE_CACHED_OPEN_PAIR_RUN;injectivity "sum";PAIR_EQ;FST;SND];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env first /\
   source_fuelRuns(\fuel.source_call_defeq(source_pureKnot mode fuel)env d A1 A2)ok`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_DEFEQ_RUN_LOCAL];ALL_TAC] THEN
  ASM_CASES_TAC `ok:bool` THENL
   [SUBGOAL_THEN `?ob.source_cachedCallDefeq r(SUC d)
     (source_inst1(EFVar d A2)0 b1)(source_inst1(EFVar d A2)0 b2)first=INR(ob,next) /\
     value=SOME ob` (X_CHOOSE_THEN `ob:bool` STRIP_ASSUME_TAC) THENL
     [ASM_MESON_TAC[SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN];ALL_TAC] THEN
    SUBGOAL_THEN `source_cachedOK mode env next /\ source_fuelRuns(\fuel.
     source_call_defeq(source_pureKnot mode fuel)env(SUC d)
      (source_inst1(EFVar d A2)0 b1)(source_inst1(EFVar d A2)0 b2))ob`
     STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_DEFEQ_RUN_LOCAL];ALL_TAC] THEN
    MP_TAC(ISPECL [`\fuel.source_call_defeq(source_pureKnot mode fuel)env d A1 A2`;
     `\fuel.source_call_defeq(source_pureKnot mode fuel)env(SUC d)
      (source_inst1(EFVar d A2)0 b1)(source_inst1(EFVar d A2)0 b2)`;
     `T`;`ob:bool`]SOURCE_FUEL_RUNS_COMMON) THEN
    ASM_REWRITE_TAC[SOURCE_KNOT_BINARY_FAMILY_MONOTONE;SOURCE_FUEL_RUNS] THEN
    MESON_TAC[SOURCE_BIND_INR];
    RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN
    ASM_REWRITE_TAC[SOURCE_FUEL_RUNS] THEN ASM_MESON_TAC[SOURCE_BIND_INR]]);;
let SOURCE_CACHED_QUICK_SIMULATION = prove
 (`!mode env r d a b st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d a /\ source_frame d b /\ source_cachedQuickDefeq mode r d a b st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_quickDefEq mode(source_pureKnot mode fuel)env d a b)value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `a:kexpr=b` THENL
   [RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_QUICK_DEFEQ;SOURCE_CACHED_PURE_RUN]) THEN
    ASM_REWRITE_TAC[SOURCE_QUICK_DEFEQ;SOURCE_FUEL_RUNS_PURE] THEN ASM_MESON_TAC[];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `a:kexpr`(cases "kexpr")) THEN
  STRUCT_CASES_TAC(ISPEC `b:kexpr`(cases "kexpr")) THEN
  RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_QUICK_DEFEQ;
   SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN]) THEN
  ASM_REWRITE_TAC[SOURCE_QUICK_DEFEQ] THEN
  TRY(ASM_MESON_TAC[SOURCE_CACHED_PI_QUICK_SIMULATION]) THEN
  TRY(ASM_MESON_TAC[SOURCE_CACHED_COMPARE_LEVEL_SIMULATION;SOURCE_FUEL_RUNS;
    SOURCE_BIND_INR]) THEN
  TRY(ASM_MESON_TAC[SOURCE_CACHED_LAMS_SIMULATION;SOURCE_FUEL_RUNS;
    SOURCE_BIND_INR]) THEN
  ASM_MESON_TAC[SOURCE_FUEL_RUNS_PURE]);;
let SOURCE_CACHED_BOOL_TRUE_SIMULATION = prove
 (`!mode env r d a st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d a /\ source_cachedBoolTrueShortcut r d a st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_boolTrueShortcut(source_pureKnot mode fuel)env d a)value`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SOURCE_CACHED_BOOL_TRUE_SHORTCUT;
   SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?w.source_cachedCallWhnf r d a st=INR(w,next) /\ value=source_isBoolTrue w`
   (X_CHOOSE_THEN `w:kexpr` STRIP_ASSUME_TAC) THENL [ASM_MESON_TAC[];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_call_whnf(source_pureKnot mode fuel)env d a)w`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_WHNF_RUN_LOCAL];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_BOOL_TRUE_SHORTCUT;SOURCE_FUEL_RUNS] THEN
  ASM_MESON_TAC[SOURCE_BIND_INR]);;
let SOURCE_CACHED_OFFSET_SIMULATION = prove
 (`!mode env r d a b st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d a /\ source_frame d b /\ source_cachedDefeqOffset r d a b st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_defeqOffset(source_pureKnot mode fuel)env d a b)value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_DEFEQ_OFFSET]) THEN REWRITE_TAC[SOURCE_DEFEQ_OFFSET] THEN
  REPEAT(FIRST[source_refinement_match_case_tac;source_refinement_cond_tac] THEN
   ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(ASM_REWRITE_RULE[
    SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN])) THEN
  ASM_MESON_TAC[SOURCE_NAT_PRED_FRAME;SOURCE_CACHED_DEFEQ_RUN_LOCAL;
   SOURCE_FUEL_RUNS;SOURCE_BIND_INR;SOURCE_FUEL_RUNS_PURE]);;
let SOURCE_CACHED_UNFOLD_PROJ_APP_SIMULATION = prove
 (`!mode env r d e st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d e /\ source_cachedTryUnfoldProjApp r d e st=INR(value,next) ==>
   source_cachedOK mode env next /\ (!out.value=SOME out ==> source_frame d out) /\
   source_fuelRuns(\fuel.source_tryUnfoldProjApp(source_pureKnot mode fuel)env d e)value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `source_headIsProj e` THENL
   [ALL_TAC;RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_TRY_UNFOLD_PROJ_APP;
     SOURCE_CACHED_PURE_RUN]) THEN
    ASM_REWRITE_TAC[SOURCE_TRY_UNFOLD_PROJ_APP;SOURCE_FUEL_RUNS_PURE;distinctness "option"] THEN
    ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN `?out.source_cachedCallWhnfCore r F d e st=INR(out,next) /\
   value=(if out=e then NONE else SOME out)` (X_CHOOSE_THEN `out:kexpr` STRIP_ASSUME_TAC) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_TRY_UNFOLD_PROJ_APP;SOURCE_CACHED_BIND_RUN;SOURCE_CACHED_PURE_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env next /\ source_frame d out /\
   source_fuelRuns(\fuel.source_call_whnfcore(source_pureKnot mode fuel)F env d e)out`
   STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_CORE_RUN_LOCAL];ALL_TAC] THEN
  ASM_REWRITE_TAC[SOURCE_TRY_UNFOLD_PROJ_APP;SOURCE_FUEL_RUNS] THEN
  ASM_MESON_TAC[SOURCE_BIND_INR;distinctness "option";injectivity "option"]);;
let source_cached_quick_equality_theorems=[
 "SOURCE_KNOT_QUICK_MONOTONE",SOURCE_KNOT_QUICK_MONOTONE;
 "SOURCE_CACHED_PI_QUICK_SIMULATION",SOURCE_CACHED_PI_QUICK_SIMULATION;
 "SOURCE_CACHED_QUICK_SIMULATION",SOURCE_CACHED_QUICK_SIMULATION;
 "SOURCE_CACHED_BOOL_TRUE_SIMULATION",SOURCE_CACHED_BOOL_TRUE_SIMULATION;
 "SOURCE_CACHED_OFFSET_SIMULATION",SOURCE_CACHED_OFFSET_SIMULATION;
 "SOURCE_CACHED_UNFOLD_PROJ_APP_SIMULATION",SOURCE_CACHED_UNFOLD_PROJ_APP_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED QUICK EQUALITY VERIFIED] %s\n%!" name)source_cached_quick_equality_theorems;;
