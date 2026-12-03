(* iotaCertsFullIAux's real argument traversal. Its bvar re-entry clears a
   nonempty accumulator before inspecting the same argument again. The
   empty-accumulator head is factored explicitly, so list recursion has
   no invented cutoff and the re-entry equation is proved below. *)
open Con_leche;;
open Source_inference;;
open Source_iota;;
open Source_syntax;;
open Source_io_app;;
open Source_list_inst;;
open Source_bulk_instantiation;;
open Source_cached_calls;;
open Source_cached_invariant;;
open Source_cached_effect_simulation;;
open Source_cached_call_composition;;
open Source_cached_comparison_lists;;
open Source_cached_instantiation_cache;;
open Source_cached_memo_lanes;;
open Source_cached_bulk_step_joins;;
open Source_fuel_run_composition;;
open Source_success_refinement;;
open Source_knot_fuel_monotone;;
open Source_refinement_iota;;
let SOURCE_CACHED_IOTA_CERT_BINDER = new_definition
 `source_cachedIotaCertBinder
   (tail:kexpr->kexpr list->source_cached_state->source_error+(bool#source_cached_state)) r d arg dom body acc=
   source_cachedBind(source_cachedInstList dom acc 0)(\openedDom.
    source_cachedBind(source_cachedCallInfer r d arg)(\ta.
     source_cachedBind(source_cachedCallDefeq r d ta openedDom)(\ok.
      if ok then tail body(CONS arg acc) else source_cachedPure F)))`;;
let SOURCE_CACHED_IOTA_CERT_HEAD = new_definition
 `source_cachedIotaCertHead tail r d arg ty acc=match ty with
   EForall dom body->source_cachedIotaCertBinder tail r d arg dom body acc
  | _->source_cachedPure F`;;
let SOURCE_CACHED_IOTA_CERTS = new_recursive_definition list_RECURSION
 `(!r d ty acc.source_cachedIotaCerts [] r d ty acc=source_cachedPure T) /\
  (!arg rest r d ty acc.source_cachedIotaCerts(CONS arg rest)r d ty acc=
    let tail=(\nextTy nextAcc.source_cachedIotaCerts rest r d nextTy nextAcc) in
    match ty with
     EForall dom body->source_cachedIotaCertBinder tail r d arg dom body acc
    | EBVar i->if acc=[] then source_cachedPure F else
      source_cachedBind(source_cachedInstList ty acc 0)(\opened.
       source_cachedIotaCertHead tail r d arg opened [])
    | _->source_cachedPure F)`;;
let SOURCE_CACHED_IOTA_CERTS_EMPTY_HEAD = prove
 (`!arg rest r d ty.source_cachedIotaCerts(CONS arg rest)r d ty []=
   source_cachedIotaCertHead(\nextTy nextAcc.source_cachedIotaCerts rest r d nextTy nextAcc)r d arg ty []`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ty:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_CACHED_IOTA_CERTS;SOURCE_CACHED_IOTA_CERT_HEAD;LET_DEF;LET_END_DEF]);;
let SOURCE_CACHED_IOTA_CERTS_BVAR_REENTRY = prove
 (`!arg rest r d i v acc.source_cachedIotaCerts(CONS arg rest)r d(EBVar i)(CONS v acc)=
   source_cachedBind(source_cachedInstList(EBVar i)(CONS v acc)0)
    (\opened.source_cachedIotaCerts(CONS arg rest)r d opened [])`,
  REWRITE_TAC[SOURCE_CACHED_IOTA_CERTS;LET_DEF;LET_END_DEF;NOT_CONS_NIL;
    SOURCE_CACHED_IOTA_CERTS_EMPTY_HEAD]);;
let SOURCE_KNOT_IOTA_CERTS_MONOTONE = prove
 (`!mode env d args ty.source_fuelMonotone
   (\fuel.source_iotaCertsFull args(source_pureKnot mode fuel)env d ty)`,
  REWRITE_TAC[SOURCE_FUEL_MONOTONE] THEN
  MESON_TAC[SOURCE_IOTA_CERTS_REFINES;SOURCE_KNOT_FUEL_REFINES;SOURCE_RESULT_REFINES]);;
let SOURCE_IOTA_CERTS_TRUE_JOIN = prove
 (`!mode env d arg rest dom body ta value.
   source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env d arg)ta /\
   source_fuelRuns(\fuel.source_call_defeq(source_pureKnot mode fuel)env d ta dom)T /\
   source_fuelRuns(\fuel.source_iotaCertsFull rest(source_pureKnot mode fuel)env d(source_inst1 arg 0 body))value ==>
   source_fuelRuns(\fuel.source_iotaCertsFull(CONS arg rest)(source_pureKnot mode fuel)env d(EForall dom body))value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\fuel.source_call_infer(source_pureKnot mode fuel)env d arg`;
    `\fuel.source_call_defeq(source_pureKnot mode fuel)env d ta dom`;
    `\fuel.source_iotaCertsFull rest(source_pureKnot mode fuel)env d(source_inst1 arg 0 body)`;
    `ta:kexpr`;`T`;`value:bool`]SOURCE_FUEL_RUNS_THREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_KNOT_BINARY_FAMILY_MONOTONE;SOURCE_KNOT_IOTA_CERTS_MONOTONE] THEN
    MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN EXISTS_TAC `fuel:num` THEN
    ASM_REWRITE_TAC[SOURCE_IOTA_CERTS_FULL;SOURCE_BIND_INR]]);;
let SOURCE_IOTA_CERTS_FALSE_JOIN = prove
 (`!mode env d arg rest dom body ta.
   source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env d arg)ta /\
   source_fuelRuns(\fuel.source_call_defeq(source_pureKnot mode fuel)env d ta dom)F ==>
   source_fuelRuns(\fuel.source_iotaCertsFull(CONS arg rest)(source_pureKnot mode fuel)env d(EForall dom body))F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\fuel.source_call_infer(source_pureKnot mode fuel)env d arg`;
    `\fuel.source_call_defeq(source_pureKnot mode fuel)env d ta dom`;`ta:kexpr`;`F`]SOURCE_FUEL_RUNS_COMMON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SOURCE_KNOT_BINARY_FAMILY_MONOTONE] THEN
    MESON_TAC[SOURCE_KNOT_UNARY_FAMILY_MONOTONE;SOURCE_CACHED_UNARY_PURE];
    REWRITE_TAC[SOURCE_FUEL_RUNS] THEN DISCH_THEN(X_CHOOSE_TAC `fuel:num`) THEN EXISTS_TAC `fuel:num` THEN
    ASM_REWRITE_TAC[SOURCE_IOTA_CERTS_FULL;SOURCE_BIND_INR]]);;
let SOURCE_CACHED_IOTA_BINDER_SIMULATION = prove
 (`!mode env r d arg rest dom body acc tail st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d arg /\ source_frame d(source_instantiateList acc(EForall dom body)0) /\
   (!ty vs before answer after.source_cachedOK mode env before /\
     source_frame d(source_instantiateList vs ty 0) /\ tail ty vs before=INR(answer,after) ==>
     source_cachedOK mode env after /\ source_fuelRuns
      (\fuel.source_iotaCertsFull rest(source_pureKnot mode fuel)env d(source_instantiateList vs ty 0))answer) /\
   source_cachedIotaCertBinder tail r d arg dom body acc st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_fuelRuns
    (\fuel.source_iotaCertsFull(CONS arg rest)(source_pureKnot mode fuel)env d
      (source_instantiateList acc(EForall dom body)0))value`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?openedDom ta ok s1 s2 s3.
    source_cachedInstList dom acc 0 st=INR(openedDom,s1) /\
    source_cachedCallInfer r d arg s1=INR(ta,s2) /\
    source_cachedCallDefeq r d ta openedDom s2=INR(ok,s3) /\
    (if ok then tail body(CONS arg acc)s3 else source_cachedPure F s3)=INR(value,next)`
    (X_CHOOSE_THEN `openedDom:kexpr`(X_CHOOSE_THEN `ta:kexpr`(X_CHOOSE_THEN `ok:bool`
     (X_CHOOSE_THEN `s1:source_cached_state`(X_CHOOSE_THEN `s2:source_cached_state`
      (X_CHOOSE_THEN `s3:source_cached_state` STRIP_ASSUME_TAC)))))) THENL
   [ASM_MESON_TAC[SOURCE_CACHED_IOTA_CERT_BINDER;SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
  SUBGOAL_THEN `openedDom=source_instantiateList acc dom 0 /\ source_cachedOK mode env s1`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_INST_LIST_EXACT];ALL_TAC] THEN
  SUBGOAL_THEN `source_frame d openedDom /\
    source_frame d(source_instantiateList(CONS arg acc)body 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SOURCE_INSTANTIATE_LIST_PI;SOURCE_FRAME_PI_PARTS;
      SOURCE_INSTANTIATE_LIST_CONS;SOURCE_FRAME_INSTANTIATE;ONE];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s2 /\ source_frame d ta /\
    source_fuelRuns(\fuel.source_call_infer(source_pureKnot mode fuel)env d arg)ta`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_INFER_RUN_LOCAL];ALL_TAC] THEN
  SUBGOAL_THEN `source_cachedOK mode env s3 /\
    source_fuelRuns(\fuel.source_call_defeq(source_pureKnot mode fuel)env d ta openedDom)ok`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_DEFEQ_RUN_LOCAL];ALL_TAC] THEN
  ASM_CASES_TAC `ok:bool` THENL
   [SUBGOAL_THEN `source_cachedOK mode env next /\ source_fuelRuns
     (\fuel.source_iotaCertsFull rest(source_pureKnot mode fuel)env d
       (source_instantiateList(CONS arg acc)body 0))value` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[];ALL_TAC] THEN
    ASM_MESON_TAC[SOURCE_IOTA_CERTS_TRUE_JOIN;SOURCE_INSTANTIATE_LIST_PI;SOURCE_INSTANTIATE_LIST_CONS;ONE];
    RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN
    ASM_MESON_TAC[SOURCE_IOTA_CERTS_FALSE_JOIN;SOURCE_INSTANTIATE_LIST_PI]]);;
let SOURCE_CACHED_IOTA_HEAD_SIMULATION = prove
 (`!mode env r d arg rest ty tail st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   source_frame d arg /\ source_frame d ty /\
   (!t vs before answer after.source_cachedOK mode env before /\
     source_frame d(source_instantiateList vs t 0) /\ tail t vs before=INR(answer,after) ==>
     source_cachedOK mode env after /\ source_fuelRuns
      (\fuel.source_iotaCertsFull rest(source_pureKnot mode fuel)env d(source_instantiateList vs t 0))answer) /\
   source_cachedIotaCertHead tail r d arg ty []st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_iotaCertsFull(CONS arg rest)(source_pureKnot mode fuel)env d ty)value`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ty:kexpr`(cases "kexpr")) THEN
  REWRITE_TAC[SOURCE_CACHED_IOTA_CERT_HEAD] THEN STRIP_TAC THEN
  TRY(ASM_MESON_TAC[SOURCE_CACHED_IOTA_BINDER_SIMULATION;SOURCE_INSTANTIATE_LIST_NIL]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_PURE_RUN]) THEN
  ASM_REWRITE_TAC[SOURCE_IOTA_CERTS_FULL;SOURCE_FUEL_RUNS_PURE] THEN ASM_MESON_TAC[]);;
let SOURCE_CACHED_IOTA_CERTS_SIMULATION = prove
 (`!args mode env r d ty acc st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   ALL(source_frame d)args /\ source_frame d(source_instantiateList acc ty 0) /\
   source_cachedIotaCerts args r d ty acc st=INR(value,next) ==>
   source_cachedOK mode env next /\ source_fuelRuns
    (\fuel.source_iotaCertsFull args(source_pureKnot mode fuel)env d(source_instantiateList acc ty 0))value`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SOURCE_CACHED_IOTA_CERTS;SOURCE_CACHED_PURE_RUN;SOURCE_IOTA_CERTS_FULL;
      SOURCE_FUEL_RUNS_PURE] THEN MESON_TAC[];ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!term vs before answer after.source_cachedOK mode env before /\
    source_frame d(source_instantiateList vs term 0) /\
    source_cachedIotaCerts t r d term vs before=INR(answer,after) ==>
    source_cachedOK mode env after /\ source_fuelRuns
     (\fuel.source_iotaCertsFull t(source_pureKnot mode fuel)env d(source_instantiateList vs term 0))answer`
    ASSUME_TAC THENL [ASM_MESON_TAC[ALL];ALL_TAC] THEN
  ASM_CASES_TAC `?i.ty=EBVar i` THENL
   [UNDISCH_TAC `?i.ty=EBVar i` THEN DISCH_THEN(X_CHOOSE_THEN `i:num` SUBST_ALL_TAC) THEN
    ASM_CASES_TAC `acc:kexpr list=[]` THENL
     [RULE_ASSUM_TAC(ASM_REWRITE_RULE[SOURCE_CACHED_IOTA_CERTS;LET_DEF;LET_END_DEF;SOURCE_CACHED_PURE_RUN]) THEN
      ASM_REWRITE_TAC[SOURCE_INSTANTIATE_LIST_NIL;SOURCE_IOTA_CERTS_FULL;SOURCE_FUEL_RUNS_PURE] THEN ASM_MESON_TAC[];
      SUBGOAL_THEN `?opened interim.source_cachedInstList(EBVar i)acc 0 st=INR(opened,interim) /\
        source_cachedIotaCertHead(\term vs.source_cachedIotaCerts t r d term vs)r d h opened []interim=INR(value,next)`
        (X_CHOOSE_THEN `opened:kexpr`(X_CHOOSE_THEN `interim:source_cached_state` STRIP_ASSUME_TAC)) THENL
       [ASM_MESON_TAC[SOURCE_CACHED_IOTA_CERTS;LET_DEF;LET_END_DEF;SOURCE_CACHED_BIND_RUN];ALL_TAC] THEN
      SUBGOAL_THEN `opened=source_instantiateList acc(EBVar i)0 /\ source_cachedOK mode env interim`
        STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[SOURCE_CACHED_INST_LIST_EXACT];ALL_TAC] THEN
      ASM_MESON_TAC[SOURCE_CACHED_IOTA_HEAD_SIMULATION;ALL]];ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `ty:kexpr`(cases "kexpr")) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SOURCE_CACHED_IOTA_CERTS;LET_DEF;LET_END_DEF;SOURCE_CACHED_PURE_RUN]) THEN
  TRY(ASM_MESON_TAC[SOURCE_CACHED_IOTA_BINDER_SIMULATION;ALL]) THEN
  ASM_REWRITE_TAC[SOURCE_INSTANTIATE_LIST_FVAR;SOURCE_INSTANTIATE_LIST_APP;SOURCE_INSTANTIATE_LIST_LAM;
    SOURCE_INSTANTIATE_LIST_SORT;SOURCE_INSTANTIATE_LIST_CONST;SOURCE_INSTANTIATE_LIST_LET;
    SOURCE_INSTANTIATE_LIST_LIT;SOURCE_INSTANTIATE_LIST_PROJ;SOURCE_IOTA_CERTS_FULL;SOURCE_FUEL_RUNS_PURE] THEN
  ASM_MESON_TAC[]);;
let SOURCE_CACHED_IOTA_CERTS_FULL_SIMULATION = prove
 (`!args mode env r d ty st value next.
   source_cachedCallsSim mode env r(source_pureKnot mode) /\ source_cachedOK mode env st /\
   ALL(source_frame d)args /\ source_frame d ty /\
   source_cachedIotaCerts args r d ty []st=INR(value,next) ==>
   source_cachedOK mode env next /\
   source_fuelRuns(\fuel.source_iotaCertsFull args(source_pureKnot mode fuel)env d ty)value`,
  MESON_TAC[SOURCE_CACHED_IOTA_CERTS_SIMULATION;SOURCE_INSTANTIATE_LIST_NIL]);;
let source_cached_iota_certificates_theorems=[
 "SOURCE_CACHED_IOTA_CERTS_EMPTY_HEAD",SOURCE_CACHED_IOTA_CERTS_EMPTY_HEAD;
 "SOURCE_CACHED_IOTA_CERTS_BVAR_REENTRY",SOURCE_CACHED_IOTA_CERTS_BVAR_REENTRY;
 "SOURCE_KNOT_IOTA_CERTS_MONOTONE",SOURCE_KNOT_IOTA_CERTS_MONOTONE;
 "SOURCE_IOTA_CERTS_TRUE_JOIN",SOURCE_IOTA_CERTS_TRUE_JOIN;
 "SOURCE_IOTA_CERTS_FALSE_JOIN",SOURCE_IOTA_CERTS_FALSE_JOIN;
 "SOURCE_CACHED_IOTA_BINDER_SIMULATION",SOURCE_CACHED_IOTA_BINDER_SIMULATION;
 "SOURCE_CACHED_IOTA_HEAD_SIMULATION",SOURCE_CACHED_IOTA_HEAD_SIMULATION;
 "SOURCE_CACHED_IOTA_CERTS_SIMULATION",SOURCE_CACHED_IOTA_CERTS_SIMULATION;
 "SOURCE_CACHED_IOTA_CERTS_FULL_SIMULATION",SOURCE_CACHED_IOTA_CERTS_FULL_SIMULATION];;
let ()=List.iter(fun(name,th)->if hyp th<>[] || frees(concl th)<>[] then failwith("Nonclosed theorem "^name);
 Printf.printf "[SOURCE CACHED IOTA CERTIFICATES VERIFIED] %s\n%!" name)source_cached_iota_certificates_theorems;;
